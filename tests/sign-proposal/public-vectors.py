"""Generate a freestanding test with the public edge inputs from the pinned generator."""

import argparse
import hashlib
import hmac

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def be(value):
    return value.to_bytes(32, "big")


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u and (y + v) % P == 0:
        return None
    slope = (3 * x * x * pow(2 * y, -1, P) if x == u
             else (v - y) * pow(u - x, -1, P)) % P
    w = (slope * slope - x - u) % P
    return w, (slope * (x - w) - y) % P


def scalar_x(k):
    accum, point = None, G
    while k:
        if k & 1:
            accum = add(accum, point)
        point = add(point, point)
        k >>= 1
    return accum[0]


def candidate(key, digest, nonce):
    if nonce == 0 or nonce >= N:
        return None
    r = scalar_x(nonce) % N
    s = (digest + r * key) * pow(nonce, -1, N) % N
    if r and s:
        return be(r) + be(min(s, N - s)), s > N // 2
    return None


def signature(key, digest):
    def mac(k, message):
        return hmac.digest(k, message, hashlib.sha256)

    encoding = be(key) + be(digest % N)
    k, v = bytes(32), bytes([1]) * 32
    for separator in (b"\x00", b"\x01"):
        k = mac(k, v + separator + encoding)
        v = mac(k, v)
    for i in range(8):
        v = mac(k, v)
        result = candidate(key, digest, int.from_bytes(v, "big"))
        if result is not None:
            return result, i
        k = mac(k, v + b"\x00")
        v = mac(k, v)
    raise RuntimeError("Public fixture exhausted its candidate stream")


def array(data):
    return "{" + ",".join(f"0x{byte:02x}" for byte in data) + "}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("real", "exhausted", "retry"), default="real")
    args = parser.parse_args()
    vectors = []
    if args.mode == "real":
        for i, (key, digest) in enumerate(zip(
                [1, 2, 3, N - 1, N - 2], [0, 2**256 - 1, N, N - 1, N + 5])):
            (sig, high), index = signature(key, digest)
            vectors.append((key, digest, sig, 0))
            print(f"/* sign_{i}: candidate {index + 1}, prenormalization high-s={high} */")
    if args.mode == "exhausted":
        vectors.append((1, 0, bytes([165]) * 64, 11))
    if args.mode == "retry":
        # Calls 5, 8 and 11 supply nonce candidates zero, one and two.
        sig, _ = candidate(1, 0, 1)
        vectors.append((1, 0, sig, 0))
    for invalid in (0, N, N + 1, 2**256 - 1):
        vectors.append((invalid, 0, bytes([165]) * 64, 4))
    print("""
#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif
""")
    if args.mode != "real":
        retry = int(args.mode == "retry")
        print(f"""
static unsigned macCalls;
CORE_ABI unsigned long long crypto_hmac_sha256(const void *key, const void *message,
                                void *scratch, unsigned char *output) {{
    (void)key; (void)message; (void)scratch;
    ++macCalls;
    for (unsigned i = 0; i < 32; ++i) output[i] = 0;
    if ({retry} && macCalls == 8) output[31] = 1;
    if ({retry} && macCalls == 11) output[31] = 2;
    return 0;
}}
""")
    print("""
extern CORE_ABI unsigned long long crypto_secp256k1_sign_bounded_proposal(
    const unsigned char *, const unsigned char *, unsigned char *);

static const struct {
    unsigned char key[32], digest[32], output[64];
    unsigned long long status;
} vectors[] = {""")
    for key, digest, sig, status in vectors:
        print(f"    {{{array(be(key))},{array(be(digest))},{array(sig)},{status}}},")
    print("""};

int run_vectors(void) {
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        unsigned char output[64];
        for (unsigned j = 0; j < sizeof(output); ++j) output[j] = 165;
        unsigned long long status = crypto_secp256k1_sign_bounded_proposal(
            vectors[i].key, vectors[i].digest, output);
        if (status != vectors[i].status) return 10 + i;
        for (unsigned j = 0; j < sizeof(output); ++j)
            if (output[j] != vectors[i].output[j]) return 30 + i;
    }""")
    if args.mode != "real":
        print("    if (macCalls != 28) return 60;")
    print("""    return 0;
}

#if defined(__linux__)
__attribute__((noreturn)) void _start(void) {
    int status = run_vectors();
#if defined(__x86_64__)
    asm volatile("syscall" : : "a"(60), "D"(status) : "rcx", "r11", "memory");
#elif defined(__aarch64__)
    register long number asm("x8") = 93;
    register long arg asm("x0") = status;
    asm volatile("svc #0" : : "r"(number), "r"(arg) : "memory");
#elif defined(__riscv)
    register long number asm("a7") = 93;
    register long arg asm("a0") = status;
    asm volatile("ecall" : : "r"(number), "r"(arg) : "memory");
#endif
    __builtin_unreachable();
}
#elif !defined(_WIN32)
int main(void) { return run_vectors(); }
#endif
""")


if __name__ == "__main__":
    main()
