"""Extract the verification cases from the pinned asm-crypto vector generator's output."""

import argparse
import hashlib
import io
import json
from pathlib import Path

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P = 2**256 - 2**32 - 977
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

SOURCES = {
    "secp256k1-generated.bin": "3ca0cca9a545721678ede335fb7228960c406827283faa753bbdcb4946553228",
    "ecdsa-wycheproof.bin": "9d74712ab15a055eec7ad1e1fd3b58bfd21519d4c617c8cc5ae215d805ba660f",
    "devp2p.bin": "59fe1513e63b26fa43b3205babbb5f1fb66843502385aca55d07fc6e74bea8ac",
}


def u64(reader):
    return int.from_bytes(take(reader, 8), "little")


def take(reader, size):
    output = reader.read(size)
    assert len(output) == size
    return output


def blob(reader):
    return take(reader, u64(reader))


def decode_file(file, checksum):
    data = file.read_bytes()
    assert hashlib.sha256(data).hexdigest() == checksum, file
    reader = io.BytesIO(data)
    assert take(reader, 8) == b"CRYPTOV2", file
    for _ in range(u64(reader)):
        kind, name = u64(reader), blob(reader).decode()
        if kind == 10:
            yield case(f"{file.name}/{name}", take(reader, 33), take(reader, 32),
                       take(reader, 64), u64(reader), u64(reader))
        elif kind == 1:
            blob(reader)
            take(reader, 32)
        elif kind == 3:
            for _ in range(3):
                blob(reader)
            take(reader, 48)
            blob(reader)
        elif kind == 5:
            take(reader, 28)
            for _ in range(3):
                blob(reader)
            take(reader, 8)
        else:
            take(reader, {6: 73, 7: 105, 8: 106, 9: 136}[kind])
    assert reader.read(1) == b"", file


def case(name, key, hash_, signature, status, valid):
    assert (len(key), len(hash_), len(signature)) == (33, 32, 64)
    assert status in (0, 5) and valid in (0, 1)
    return {"name": name, "key": key.hex(), "hash": hash_.hex(),
            "signature": signature.hex(), "status": status,
            "output": valid.to_bytes(8, "little").hex() if status == 0 else None}


def be(x):
    return x.to_bytes(32, "big")


def boundary_cases():
    generator = b"\x02" + be(GX)
    invalid_signature = bytes(64)
    for label, bad in (("bad-prefix", b"\x04" + be(GX)), ("x-equal-p", b"\x02" + be(P)),
                       ("nonsquare", b"\x02" + be(0))):
        yield case("boundary/error-priority-" + label, bad, bytes(32), invalid_signature, 5, 0)
    # For Q = G, e = -1, r = s = 1 gives R = infinity.
    yield case("boundary/infinity", generator, be(N - 1), be(1) + be(1), 0, 0)
    # For Q = G and e = s - x(G), the verification point is G when r = x(G).
    half = (N - 1) // 2
    yield case("boundary/largest-low-s", generator, be((half - GX) % N),
               be(GX) + be(half), 0, 1)
    yield case("boundary/s-above-low-s", generator, be((half + 1 - GX) % N),
               be(GX) + be(half + 1), 0, 0)
    # A point above n with e = 0 and s = r must reduce its x coordinate once.
    x = N + 2
    y = pow((x**3 + 7) % P, (P + 1) // 4, P)
    assert y * y % P == (x**3 + 7) % P
    yield case("boundary/affine-x-above-order", bytes([2 | (y & 1)]) + be(x), bytes(32),
               be(x - N) + be(x - N), 0, 1)


def extract(directory):
    published = [item for name, checksum in SOURCES.items()
                 for item in decode_file(directory / name, checksum)]
    return published + list(boundary_cases())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("supplier_vectors", type=Path)
    args = parser.parse_args()
    print(json.dumps(extract(args.supplier_vectors), indent=2))
