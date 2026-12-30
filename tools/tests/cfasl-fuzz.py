#!/usr/bin/env python3
"""cfasl-fuzz.py DIR BASEPORT: sends each request file of DIR to the binary
port whole, then damaged in many ways (each byte set to 0, 255, 127 and a
random value, each cut short at every length, runs of random bytes, parts
repeated or dropped, huge counts put in), each on a connection of its own.
After each the text port must still answer (+ 1 2). The random choices come
from a fixed seed, so a run can be repeated. See cfasl-fuzz-test.sh."""
import glob, os, random, socket, sys

directory, base = sys.argv[1], int(sys.argv[2])
rng = random.Random(20261230)

def send(data, wait=0.2):
    """Send DATA to the binary port; return the bytes that come back (maybe none)."""
    try:
        s = socket.create_connection(("127.0.0.1", base + 14), timeout=10)
    except OSError:
        return None
    got = b""
    try:
        s.settimeout(wait)
        s.sendall(data)
        try:
            got = s.recv(4096)
        except (socket.timeout, OSError):
            pass
    except OSError:
        pass
    finally:
        try: s.close()
        except OSError: pass
    return got

def alive():
    try:
        s = socket.create_connection(("127.0.0.1", base + 1), timeout=10)
        s.settimeout(60)
        s.sendall(b"(+ 1 2)\n")
        line = s.makefile("rb").readline()
        s.close()
        return line.strip() == b"200 3"
    except OSError:
        return False

def damaged(data):
    for i in range(len(data)):
        for value in (0, 255, 127, rng.randrange(256)):
            if value != data[i]:
                yield "byte %d := %d" % (i, value), data[:i] + bytes([value]) + data[i + 1:]
    for i in range(len(data)):
        yield "cut at %d" % i, data[:i]
    for _ in range(60):
        i = rng.randrange(len(data)); k = rng.randrange(1, 9)
        yield "random run at %d" % i, data[:i] + bytes(rng.randrange(256) for _ in range(k)) + data[i + k:]
    for _ in range(30):
        i = rng.randrange(len(data)); j = rng.randrange(i, len(data))
        yield "repeat %d..%d" % (i, j), data[:j] + data[i:j] * rng.randrange(2, 50) + data[j:]
        yield "drop %d..%d" % (i, j), data[:i] + data[j:]
    for i in range(len(data)):
        # a four-byte count of two thousand million in every place
        yield "huge count at %d" % i, data[:i] + b"\x7f\xff\xff\xff" + data[i + 4:]
    yield "sent twice", data + data
    yield "sent with rubbish after", data + bytes(rng.randrange(256) for _ in range(64))

files = sorted(glob.glob(os.path.join(directory, "req-*.bin")))
n = ok = 0
show = os.environ.get("CFASL_FUZZ_SHOW")
for path in files:
    data = open(path, "rb").read()
    n += 1
    got = send(data, 30)
    if got and alive():
        ok += 1
    else:
        print("CFASLFUZZ %s whole: reply %r" % (os.path.basename(path), got))
    recent = []
    for what, bad in damaged(data):
        n += 1
        got = send(bad)
        recent = (recent + [what])[-6:]
        if alive():
            ok += 1
        else:
            # the wait for a reply is short, so the request that did the
            # harm is this one or one of the few before it
            print("CFASLFUZZ %s: the server did not answer after one of: %s" % (os.path.basename(path), "; ".join(recent)))
            if not alive():
                print("CFASLFUZZ the server is gone; stopping")
                print("CFASLFUZZ %d of %d" % (ok, n))
                sys.exit(1)
        if show:
            print("  %s %s => %r" % (os.path.basename(path), what, (got or b"")[:40]))
# every whole request once more at the end: all the damage together has left the port working
for path in files:
    n += 1
    if send(open(path, "rb").read(), 30) and alive():
        ok += 1
    else:
        print("CFASLFUZZ %s whole at the end: not answered" % os.path.basename(path))
print("CFASLFUZZ %d of %d" % (ok, n))
