"""
Roblox freecam viewfinder on your Android phone or iPhone (Windows PC, no injection).

PC    : pip install -r requirements.txt
Run   : python gyro.py
Phone : same Wi-Fi, open the printed https:// address in Chrome
        (certificate warning: Advanced -> Proceed). Hold upright, or sideways with the top LEFT.
        iPhone: use Safari and trust the certificate once, see README.md
Photos: saved in a "shots" folder next to this file.
"""
import asyncio
import io
import ctypes
import datetime
import ipaddress
import json
import math
import os
import random
import re
import secrets
import socket
import ssl
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from ctypes import wintypes

import mss
from PIL import Image
from aiohttp import WSMsgType, web
from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import rsa
from cryptography.x509.oid import ExtendedKeyUsageOID, NameOID

# ---------------- settings ----------------
PORT = 8443
WINDOW_TITLE = "Roblox"  # controls the window in front if its title contains this
DEADZONE = 0.015         # rad/s, raise if the camera drifts
TILT_SPEED = 45          # degrees per second your freecam rolls while Z/C held
SHAKE_STEPS = 2          # footsteps per second
OIS_SHAKE = 3.5          # NO OIS vibration size, raise for more
OIS_RATE = 18            # NO OIS jolts per second
ZOOM_TIME = 0.35         # seconds a lens switch takes
CRASH_ZOOM = 12          # scroll notches the CRASH button punches in
CRASH_TIME = 0.1         # seconds the punch takes
VIEW_WIDTH = 960         # phone picture width, lower = less lag
VIEW_QUALITY = 55        # JPEG quality
ADB_DIR = r"C:\platform-tools"   # folder that contains adb.exe (Android Platform-Tools)
# ------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
CA_CERT, CA_KEY, SITE_CERT, SITE_KEY = (
    os.path.join(HERE, n)
    for n in ("gyro_ca.crt", "gyro_ca_key.pem", "gyro_cert.pem", "gyro_key.pem"))
TOKEN_FILE = os.path.join(HERE, "gyro_token.txt")


def load_token():
    """Secret part of the link, so others on your Wi-Fi can't control your PC.
    Kept between runs so a Home Screen icon keeps working. Delete the file for a new one."""
    try:
        with open(TOKEN_FILE) as f:
            token = f.read().strip()
        if token:
            return token
    except OSError:
        pass
    token = secrets.token_hex(8)
    with open(TOKEN_FILE, "w") as f:
        f.write(token)
    return token


TOKEN = load_token()

# ---------------- fake mouse and keyboard ----------------
user32 = ctypes.windll.user32
ULONG_PTR = ctypes.c_size_t

MOVE, RIGHT_DOWN, RIGHT_UP, WHEEL = 0x0001, 0x0008, 0x0010, 0x0800
SCANCODES = {"q": 0x10, "w": 0x11, "e": 0x12, "a": 0x1E, "s": 0x1F, "d": 0x20, "z": 0x2C,
             "c": 0x2E, "arrow_up": 0x48, "arrow_down": 0x50, "shift": 0x2A}
# control on the phone -> key on the PC
PHONE_KEYS = {"fw": "w", "bk": "s", "lf": "a", "rt": "d", "up": "e", "down": "q",
              "shift": "shift", "faster": "arrow_up", "slower": "arrow_down"}


class MOUSEINPUT(ctypes.Structure):
    _fields_ = [("dx", wintypes.LONG), ("dy", wintypes.LONG),
                ("mouseData", wintypes.DWORD), ("dwFlags", wintypes.DWORD),
                ("time", wintypes.DWORD), ("dwExtraInfo", ULONG_PTR)]


class KEYBDINPUT(ctypes.Structure):
    _fields_ = [("wVk", wintypes.WORD), ("wScan", wintypes.WORD),
                ("dwFlags", wintypes.DWORD), ("time", wintypes.DWORD),
                ("dwExtraInfo", ULONG_PTR)]


class _UNION(ctypes.Union):
    _fields_ = [("mi", MOUSEINPUT), ("ki", KEYBDINPUT)]


class INPUT(ctypes.Structure):
    _fields_ = [("type", wintypes.DWORD), ("u", _UNION)]


def send(inp):
    user32.SendInput(1, ctypes.byref(inp), ctypes.sizeof(INPUT))


def mouse(flags, dx=0, dy=0, data=0):
    send(INPUT(0, _UNION(mi=MOUSEINPUT(dx, dy, data & 0xFFFFFFFF, flags, 0, 0))))


def key(name, down):
    flags = 0x0008 | (0 if down else 0x0002)
    if name.startswith("arrow_"):
        flags |= 0x0001        # arrow keys are "extended" keys
    send(INPUT(1, _UNION(ki=KEYBDINPUT(0, SCANCODES[name], flags, 0, 0))))


# ---------------- game window ----------------
def roblox_focused():
    buf = ctypes.create_unicode_buffer(256)
    user32.GetWindowTextW(user32.GetForegroundWindow(), buf, 256)
    return WINDOW_TITLE.lower() in buf.value.lower()


def window_area():
    """Left, top, width, height of the window in front, without its title bar."""
    hwnd = user32.GetForegroundWindow()
    rect, origin = wintypes.RECT(), wintypes.POINT(0, 0)
    user32.GetClientRect(hwnd, ctypes.byref(rect))
    user32.ClientToScreen(hwnd, ctypes.byref(origin))
    return origin.x, origin.y, rect.right, rect.bottom


def game_area():
    """Same, but None if Roblox is not in front or too small to capture."""
    if not roblox_focused():
        return None
    area = window_area()
    return area if min(area[2:]) >= 10 else None


# ---------------- camera control ----------------
class State:
    held = set()           # keys currently pressed
    right = False          # right mouse button currently pressed
    roll0 = 0.0            # phone tilt that counts as level
    game_roll = 0.0        # estimated tilt of the game camera
    rx = ry = 0.0          # mouse movement not sent yet
    glide_x = glide_y = 0.0   # aim still to be played out by the smoothing
    last_t = None
    last_msg = 0.0
    tapping_until = 0.0    # CENTER is busy tapping C
    tap_task = None
    zoom = 0               # scroll notches sent to the game so far
    zoom_x = zoom_v = 0.0  # eased zoom position and its speed
    zoom_fast = False      # punching in or out for a crash zoom
    shake_x = shake_y = 0.0
    step = walking = noise_x = noise_y = 0.0
    clock = next_jump = last_move = 0.0              # NO OIS effect
    jitter_x = jitter_y = thud = thud_x = stride = 0.0


s = State()


def set_key(name, want):
    if want and name not in s.held:
        key(name, True)
        s.held.add(name)
    elif not want and name in s.held:
        key(name, False)
        s.held.discard(name)


def release_all():
    for name in list(s.held):
        set_key(name, False)
    if s.right:
        mouse(RIGHT_UP)
        s.right = False
    s.rx = s.ry = s.glide_x = s.glide_y = 0.0
    s.last_t = None
    s.shake_x = s.shake_y = s.walking = 0.0


def no_stabiliser(m, dt):
    """A phone with no OIS/EIS: every hand tremor shows, every footstep thumps."""
    s.clock += dt
    if s.clock >= s.next_jump:          # jump, don't glide: that is what looks raw
        s.next_jump = s.clock + 1 / OIS_RATE
        # always swing to the other side, so it rattles instead of wandering
        s.jitter_x = math.copysign(random.uniform(0.5, 1) * OIS_SHAKE, -s.jitter_x)
        if random.random() < 0.7:
            s.jitter_y = math.copysign(random.uniform(0.5, 1) * OIS_SHAKE, -s.jitter_y)
    s.thud *= math.exp(-12 * dt)
    if m["fw"] or m["bk"] or m["lf"] or m["rt"] or m["dolly"]:
        s.stride += dt * SHAKE_STEPS
        if s.stride >= 1:
            s.stride -= 1
            s.thud, s.thud_x = 1.0, random.uniform(-2, 2)
    return s.jitter_x + s.thud_x * s.thud, s.jitter_y + 4.5 * s.thud


def shake(m, dt):
    """How far to nudge the mouse this frame for a handheld walking look.
    Built from an offset, so the camera does not drift away over time."""
    x = y = 0.0
    if m["shake"]:
        moving = m["fw"] or m["bk"] or m["lf"] or m["rt"] or m["dolly"]
        # full bounce while walking, only a gentle hand wobble when still
        s.walking += ((1.0 if moving else 0.15) - s.walking) * min(1.0, dt * 4)
        s.step += dt * 2 * math.pi * SHAKE_STEPS
        s.noise_x = 0.85 * s.noise_x + random.uniform(-0.5, 0.5)
        s.noise_y = 0.85 * s.noise_y + random.uniform(-0.5, 0.5)
        x = 7 * s.walking * math.sin(s.step / 2) + 2 * math.sin(s.step * 0.31) + s.noise_x
        y = 10 * s.walking * math.sin(s.step) + 2 * math.sin(s.step * 0.23) + s.noise_y
    if m["ois"]:
        ox, oy = no_stabiliser(m, dt)
        x, y = x + ox, y + oy
    x, y = x * m["power"], y * m["power"]          # the shake slider on the phone
    dx, dy = x - s.shake_x, y - s.shake_y
    s.shake_x, s.shake_y = x, y
    return dx, dy


def ease_zoom(target, dt, seconds=ZOOM_TIME):
    """Scroll toward the target: slow start, fast middle, soft stop."""
    w = 6 / seconds
    offset = s.zoom_x - target
    decay = math.exp(-w * dt)
    push = (s.zoom_v + w * offset) * dt
    s.zoom_v = (s.zoom_v - w * push) * decay
    s.zoom_x = target + (offset + push) * decay     # stays stable on slow frames
    while round(s.zoom_x) != s.zoom:
        step = 1 if s.zoom_x > s.zoom else -1
        mouse(WHEEL, data=120 * step)
        s.zoom += step


async def tap_c_twice():
    """Your freecam's double-tap on C, sent by the CENTER button."""
    for _ in range(2):
        if not roblox_focused():
            return
        key("c", True)
        await asyncio.sleep(0.05)
        key("c", False)
        await asyncio.sleep(0.07)


def handle(m):
    """Turn one message from the phone into mouse and key presses."""
    s.last_msg = time.monotonic()
    ax, ay, az = m["a"]
    n = math.sqrt(ax * ax + ay * ay + az * az) or 1.0
    ux, uy, uz = ax / n, ay / n, az / n          # world "up" in phone axes
    roll = math.atan2(-uy, ux)                   # + = tilted left
    if m["center"]:
        s.roll0, s.game_roll = roll, 0.0
    if not roblox_focused():
        release_all()
        return

    dt = 0.0 if s.last_t is None else min(max(m["t"] - s.last_t, 0), 0.15)
    s.last_t = m["t"]

    if m["ctap"]:
        set_key("z", False)
        set_key("c", False)
        s.tapping_until = time.monotonic() + 0.35
        s.tap_task = asyncio.get_running_loop().create_task(tap_c_twice())

    # dolly keeps its directions held, with shift for a slow, even pace
    want = {c: m[c] or c in m["dolly"] or (c == "shift" and bool(m["dolly"]))
            for c in PHONE_KEYS}
    for control, name in PHONE_KEYS.items():
        set_key(name, want[control])

    target = m["zoom"]
    if m["crash"]:
        target = max(target, min(target + CRASH_ZOOM, 20))     # 20 = top of the slider
        s.zoom_fast = True
    ease_zoom(target, dt, CRASH_TIME if s.zoom_fast else ZOOM_TIME)
    if not m["crash"] and s.zoom == target:
        s.zoom_fast = False

    wob_x, wob_y = shake(m, dt)
    want_right = bool(m["on"] or m["pt"] or m["px"] or m["py"]
                      or m["shake"] or m["ois"] or wob_x or wob_y or s.glide_x or s.glide_y)
    if want_right != s.right:
        if want_right:           # the click must land inside the game
            left, top, width, height = window_area()
            user32.SetCursorPos(left + width // 2, top + height // 2)
        mouse(RIGHT_DOWN if want_right else RIGHT_UP)
        s.right = want_right

    # touchpad and shake work with the gyro off too
    scale = m["pad"]                 # pad slider: mouse pixels per pixel of finger drag
    s.rx += wob_x
    s.ry += wob_y
    s.glide_x += m["px"] * scale
    s.glide_y += m["py"] * scale
    if m["on"]:
        # aim: measured against gravity, so it stays correct when the phone tilts
        gx, gy, gz = m["g"]
        yaw = gx * ux + gy * uy + gz * uz        # + = turning left
        rn = math.hypot(ux, uy)
        pitch = (gx * uy - gy * ux) / rn if rn > 0.2 else 0.0   # + = aiming up
        if abs(yaw) > DEADZONE:
            s.glide_x -= yaw * dt * m["sens"]
        if abs(pitch) > DEADZONE:
            s.glide_y -= pitch * dt * m["sens"]
    # smooth slider: play the aim out gradually instead of all at once
    part = 1 - math.exp(-dt / (m["smooth"] * 0.05)) if m["smooth"] else 1.0
    move_x = s.glide_x if abs(s.glide_x) < 0.5 else s.glide_x * part
    move_y = s.glide_y if abs(s.glide_y) < 0.5 else s.glide_y * part
    s.rx += move_x
    s.ry += move_y
    s.glide_x -= move_x
    s.glide_y -= move_y
    # without stabilisation the picture moves in stiff little steps, not a glide
    if not m["ois"] or time.monotonic() - s.last_move >= 1 / 30:
        s.last_move = time.monotonic()
        dx, dy = int(s.rx), int(s.ry)
        s.rx -= dx
        s.ry -= dy
        if dx or dy:
            mouse(MOVE, dx, dy)

    # tilt: hold Z / C until the game camera matches the phone
    if time.monotonic() < s.tapping_until:
        return                   # leave C alone until the double-tap is done
    err = math.remainder(roll - s.roll0 - s.game_roll, math.tau) if m["on"] else 0.0
    set_key("z", err > math.radians(1.5 if "z" in s.held else 6))
    set_key("c", err < -math.radians(1.5 if "c" in s.held else 6))
    s.game_roll += math.radians(TILT_SPEED) * dt * (("z" in s.held) - ("c" in s.held))


async def watchdog():
    # phone locked or Wi-Fi dropped: never leave a key stuck
    while True:
        await asyncio.sleep(0.1)
        if (s.held or s.right) and time.monotonic() - s.last_msg > 0.3:
            release_all()


# ---------------- picture ----------------
def open_screen():
    global screen, camera
    screen = mss.MSS()
    try:
        import dxcam           # here, because it must load in the thread that uses it
        camera = dxcam.create(output_color="BGRA", processor_backend="numpy")
    except Exception as e:
        camera = None
        print("Fast screen capture not available, using the slow one:", e)


# all screen grabs share this one thread and one grabber
capture_thread = ThreadPoolExecutor(max_workers=1, initializer=open_screen)


def grab():
    """Picture of the Roblox window only; None if it is not in front."""
    area = game_area()
    if area is None:
        return None
    left, top, width, height = area
    raw = screen.grab({"left": left, "top": top, "width": width, "height": height})
    return Image.frombytes("RGB", raw.size, raw.bgra, "raw", "BGRX")


def grab_pixels(left, top, width, height):
    """Raw BGRX pixels of part of the screen; None if nothing changed since last time."""
    global camera
    if (camera and left >= 0 and top >= 0
            and left + width <= camera.width and top + height <= camera.height):
        try:
            return camera.grab(region=(left, top, left + width, top + height))
        except Exception as e:
            camera = None
            print("Fast screen capture stopped, using the slow one until restart:", e)
    # the window is on another monitor or partly off screen
    return screen.grab({"left": left, "top": top, "width": width, "height": height}).bgra


def grab_jpeg():
    """Small picture for the phone; None if there is nothing new to show."""
    area = game_area()
    if area is None:
        return None
    left, top, width, height = area
    pixels = grab_pixels(left, top, width, height)
    if pixels is None:
        return None
    img = Image.frombuffer("RGBX", (width, height), pixels, "raw", "RGBX", 0, 1)
    if width > VIEW_WIDTH:
        # pick pixels at double size, then average 2x2 blocks: much faster than a smooth resize
        view_height = max(1, height * VIEW_WIDTH // width)
        img = img.resize((VIEW_WIDTH * 2, view_height * 2), Image.Resampling.NEAREST).reduce(2)
    b, g, r, _ = img.split()               # swap colours last, while the picture is small
    img = Image.merge("RGB", (r, g, b))
    out = io.BytesIO()
    img.save(out, "JPEG", quality=VIEW_QUALITY)
    return out.getvalue()


def save_photo(img):
    folder = os.path.join(HERE, "shots")
    os.makedirs(folder, exist_ok=True)
    img.save(os.path.join(folder, f"shot_{int(time.time() * 1000)}.png"))


async def stream(ws, ready):
    """Send the next frame only after the phone has got the last one and can keep up."""
    loop = asyncio.get_running_loop()
    while not ws.closed:
        await ready.wait()
        frame = await loop.run_in_executor(capture_thread, grab_jpeg)
        if frame:
            ready.clear()
            await ws.send_bytes(frame)
        else:                  # nothing new yet, or Roblox is not in front
            await asyncio.sleep(0.005 if roblox_focused() else 0.3)


async def take_photo(ws):
    img = await asyncio.get_running_loop().run_in_executor(capture_thread, grab)
    if img:
        await asyncio.to_thread(save_photo, img)
    await ws.send_str("photo saved on PC" if img else "click the Roblox window first")


# ---------------- web server ----------------
def local_ip():
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sock:
        sock.connect(("8.8.8.8", 80))      # sends nothing, only picks the network card
        return sock.getsockname()[0]


def usb_ip(report=None):
    """The PC's address on a USB-tethered phone, or None."""
    if report is None:
        try:
            report = subprocess.run(["ipconfig", "/all"], capture_output=True, text=True,
                                    errors="ignore", timeout=10).stdout
        except (OSError, subprocess.SubprocessError):
            return None
    # one block per network adapter; its title is the only line not indented
    for block in re.split(r"\n(?=\S)", report):
        if "Remote NDIS" in block or "Apple Mobile Device" in block:    # Android / iPhone
            found = re.search(r"IPv4[^\n:]*:\s*([\d.]+)", block)
            if found and not found[1].startswith("169.254."):
                return found[1]
    return None


def addresses():
    """Where the phone can reach this PC, USB first."""
    found = [usb_ip()]
    try:
        found.append(local_ip())             # Wi-Fi or cable to the router
    except OSError:
        pass                                 # no internet connection
    return list(dict.fromkeys(ip for ip in found if ip))


def cert_builder(name, issuer, public_key, days):
    now = datetime.datetime.now(datetime.timezone.utc)
    return (x509.CertificateBuilder()
            .subject_name(x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, name)]))
            .issuer_name(x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, issuer)]))
            .public_key(public_key).serial_number(x509.random_serial_number())
            .not_valid_before(now - datetime.timedelta(days=1))
            .not_valid_after(now + datetime.timedelta(days=days)))


def key_usage(ca):
    return x509.KeyUsage(
        digital_signature=not ca, key_encipherment=not ca, key_cert_sign=ca, crl_sign=ca,
        content_commitment=False, data_encipherment=False, key_agreement=False,
        encipher_only=False, decipher_only=False)


def save_pair(cert, cert_path, k, key_path):
    with open(cert_path, "wb") as f:
        f.write(cert.public_bytes(serialization.Encoding.PEM))
    with open(key_path, "wb") as f:
        f.write(k.private_bytes(serialization.Encoding.PEM,
                                serialization.PrivateFormat.PKCS8,
                                serialization.NoEncryption()))


def load_pair(cert_path, key_path):
    """Saved certificate and key, or None if missing, broken or about to expire."""
    try:
        with open(cert_path, "rb") as f:
            cert = x509.load_pem_x509_certificate(f.read())
        with open(key_path, "rb") as f:
            k = serialization.load_pem_private_key(f.read(), None)
    except (OSError, ValueError):
        return None
    soon = datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(days=7)
    if cert.not_valid_after_utc < soon or cert.public_key() != k.public_key():
        return None
    return cert, k


def make_ca():
    """The certificate an iPhone installs once. It signs the website's certificate."""
    k = rsa.generate_private_key(public_exponent=65537, key_size=2048)
    # only good for plain IP addresses, so a stolen key can't fake real websites
    limits = x509.NameConstraints(
        permitted_subtrees=[x509.IPAddress(ipaddress.ip_network("0.0.0.0/0")),
                            x509.DNSName("gyro-freecam.invalid")],
        excluded_subtrees=None)
    cert = (cert_builder("gyro-freecam CA", "gyro-freecam CA", k.public_key(), 3650)
            .add_extension(x509.BasicConstraints(ca=True, path_length=0), critical=True)
            .add_extension(key_usage(ca=True), critical=True)
            .add_extension(x509.SubjectKeyIdentifier.from_public_key(k.public_key()),
                           critical=False)
            .add_extension(limits, critical=False)
            .sign(k, hashes.SHA256()))
    save_pair(cert, CA_CERT, k, CA_KEY)
    return cert, k


def made_for(cert, ca, ips):
    """Is this website certificate signed by our CA and for these addresses?"""
    try:
        cert.verify_directly_issued_by(ca)
        names = cert.extensions.get_extension_for_class(x509.SubjectAlternativeName).value
    except Exception:           # wrong signer, or one from before iPhone support
        return False
    known = names.get_values_for_type(x509.IPAddress)
    return all(ipaddress.ip_address(ip) in known for ip in ips)


def prepare_certs(ips):
    """Phone browsers only give gyro access to https pages.
    A new PC address gets a new website certificate, but the CA stays the same,
    so an iPhone that trusts it does not need to install it again."""
    ca, ca_key = load_pair(CA_CERT, CA_KEY) or make_ca()
    site = load_pair(SITE_CERT, SITE_KEY)
    if site and made_for(site[0], ca, ips):
        return
    k = rsa.generate_private_key(public_exponent=65537, key_size=2048)
    cert = (cert_builder("gyro-freecam", "gyro-freecam CA", k.public_key(), 365)
            .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
            .add_extension(key_usage(ca=False), critical=True)
            .add_extension(x509.ExtendedKeyUsage([ExtendedKeyUsageOID.SERVER_AUTH]),
                           critical=False)
            .add_extension(x509.SubjectAlternativeName(
                [x509.IPAddress(ipaddress.ip_address(ip)) for ip in ips]), critical=False)
            .add_extension(x509.AuthorityKeyIdentifier.from_issuer_public_key(
                ca_key.public_key()), critical=False)
            .sign(ca_key, hashes.SHA256()))
    save_pair(cert, SITE_CERT, k, SITE_KEY)


async def ca_file(request):
    """Public half of the CA. This type makes Safari offer to install it."""
    return web.FileResponse(CA_CERT, headers={"Content-Type": "application/x-x509-ca-cert"})


async def page(request):
    return web.FileResponse(os.path.join(HERE, "page.html"))


async def socket_handler(request):
    if request.query.get("k") != TOKEN:
        return web.Response(status=403)
    ws = web.WebSocketResponse(compress=False)   # JPEGs are already compressed
    await ws.prepare(request)
    print("Phone connected")
    s.zoom, s.zoom_x, s.zoom_v = 0, 0.0, 0.0      # a fresh page starts at 1.0
    s.zoom_fast = False
    ready = asyncio.Event()
    tasks = [asyncio.create_task(stream(ws, ready))]
    try:
        async for msg in ws:
            if msg.type == WSMsgType.TEXT:
                m = json.loads(msg.data)
                if "ready" in m:
                    ready.set()
                elif "shot" in m:      # in the background, so the controls keep working
                    tasks.append(asyncio.create_task(take_photo(ws)))
                else:
                    handle(m)
    finally:
        for task in tasks:
            task.cancel()
        release_all()
        print("Phone disconnected")
    return ws


def print_qr(link):
    """Point the phone camera at this instead of typing the link."""
    try:
        import qrcode
    except ImportError:
        print("No QR code yet. Run once: pip install qrcode")
        return
    qr = qrcode.QRCode(border=2)
    qr.add_data(link)
    qr.print_ascii(invert=True)         # for a dark terminal window


async def main():
    user32.SetProcessDPIAware()
    ips = addresses()
    if not ips:
        print("No network. Connect Wi-Fi, or plug in the phone and turn on USB tethering.")
        return
    ip = ips[0]
    usb = ip == usb_ip()
    prepare_certs(ips)
    tls = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    tls.load_cert_chain(SITE_CERT, SITE_KEY)

    app = web.Application()
    app.add_routes([web.get("/", page), web.get("/ws", socket_handler),
                    web.get("/cert", ca_file)])
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT, ssl_context=tls).start()
    print(f"iPhone, first time only (see README):  https://{ip}:{PORT}/cert")
    link = f"https://{ip}:{PORT}/?k={TOKEN}"
    print("Connection: USB" if usb else "Connection: network (no USB tethering found)")
    for other in ips[1:]:
        print(f"Or over Wi-Fi:  https://{other}:{PORT}/?k={TOKEN}")
    print_qr(link)
    print("This program is FREE. If you paid for it, you got scammed.")
    print("Created by AiRiellz and aoderu")
    print("Big Thanks to Tester: pincinvisuals, jangzzproduction, imuqaT, adelard, 4stjestic")
    print("Modded by netj3t")
    print(f"Scan the QR code or open on your phone:  {link}")
    # adb forwards the phone's localhost to this PC, so the phone can use USB without tethering
    adb = os.path.join(ADB_DIR, "adb.exe")
    if not os.path.exists(adb):
        adb = "adb"                    # fall back to the PATH
    try:
        r = subprocess.run([adb, "reverse", f"tcp:{PORT}", f"tcp:{PORT}"],
                           capture_output=True, text=True, timeout=10)
        if r.returncode == 0:
            print(f"adb USB connected. On the phone open:  https://localhost:{PORT}/?k={TOKEN}")
        else:
            print("adb USB not found. adb said:", (r.stderr or r.stdout).strip())
    except (FileNotFoundError, subprocess.TimeoutExpired):
        print(f"adb needs adb.exe in {ADB_DIR}. USB tethering and Wi-Fi still work.")
    try:
        await watchdog()
    finally:
        release_all()
        await runner.cleanup()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
