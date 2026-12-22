typedef unsigned char byte;
typedef unsigned long long word;

extern word discv5_init(const byte *, byte *);
extern word discv5_step(byte *, const byte *, const byte *, byte *, byte *);
extern const byte cases[], stop[];
__asm__(".section .rodata\n.balign 8\ncases:\n.incbin \"Step.bin\"\nstop:\n.text\n");

static _Alignas(16) byte state[245392+16], scratch[65536+16], actions[81944+16];

static word get(const byte *p) {
    word x = 0;
    for (unsigned i = 8; i; i--) x = (x << 8) | p[i-1];
    return x;
}

static int filled(const byte *p, unsigned n, byte value) {
    for (unsigned i = 0; i < n; i++) if (p[i] != value) return 0;
    return 1;
}

static void put(byte *p, word x) {
    for (unsigned i = 0; i < 8; i++) p[i] = (byte)(x >> (8*i));
}

static int same(const byte *a, const byte *b, unsigned size) {
    for (unsigned i = 0; i < size; i++) if (a[i] != b[i]) return 0;
    return 1;
}

static int check(void) {
    const byte *p = cases+152;
    for (unsigned k = 0; k < 21; k++, p += 3480) {
        const byte *tick = p+24, *events = p+64, *expected = events+552;
        for (unsigned i = 0; i < sizeof state; i++) state[i] = 0xa6;
        for (unsigned i = 0; i < sizeof scratch; i++) scratch[i] = 0xa7;
        for (unsigned i = 0; i < sizeof actions; i++) actions[i] = 0xa5;
        if (discv5_init(cases, state)) return 10*k+1;
        put(scratch, get(p+8));
        put(actions, get(p+16));
        if (discv5_step(state, tick, events, scratch, actions) != get(p)) return 10*k+2;
        if (!same(state, expected, 2096)) return 10*k+3;
        if (!filled(state+2096, 245392-2096, 0)) return 10*k+4;
        if (!same(actions, p+16, 8) || !same(actions+8, expected+2096, 768)) return 10*k+5;
        if (!filled(actions+776, sizeof actions-776, 0xa5)) return 10*k+6;
        if (!filled(state+245392, 16, 0xa6) || !filled(scratch+65536, 16, 0xa7)) return 10*k+7;
        if (get(p)) {
            if (!same(scratch, p+8, 8) || !filled(scratch+8, 65536-8, 0xa7)) return 10*k+8;
        } else if (get(scratch+8) != (word)state || get(scratch+16) != (word)actions ||
                   get(scratch+24) != get(state+152)) return 10*k+9;
    }
    return p == stop ? 0 : 220;
}

#ifdef __x86_64__
__attribute__((force_align_arg_pointer))
#endif
__attribute__((noreturn)) void _start(void) {
    long code = check();
#if defined(__x86_64__)
    __asm__ volatile ("syscall" :: "a"(60L), "D"(code) : "rcx", "r11", "memory");
#elif defined(__aarch64__)
    register long a __asm__("x0") = code, n __asm__("x8") = 93;
    __asm__ volatile ("svc 0" :: "r"(a), "r"(n) : "memory");
#else
    register long a __asm__("a0") = code, n __asm__("a7") = 93;
    __asm__ volatile ("ecall" :: "r"(a), "r"(n) : "memory");
#endif
    __builtin_unreachable();
}
