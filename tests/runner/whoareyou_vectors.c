typedef unsigned char byte;
typedef unsigned long long word;
extern void discv5_on_whoareyou(byte *scratch);
extern const byte cases[], stop[];
__asm__(".section .rodata\n.balign 8\ncases:\n.incbin \"Who.bin\"\nstop:\n.text\n");

static _Alignas(16) byte m[245392];
static _Alignas(16) byte s[65536];
static _Alignas(16) byte a[2048];

static int check(void) {
    const byte *p = cases;
    for (unsigned k = 0; k < 8; k++) {
        for (unsigned i = 0; i < sizeof m; i++) m[i] = *p++;
        for (unsigned i = 0; i < sizeof s; i++) s[i] = *p++;
        for (unsigned i = 0; i < sizeof a; i++) a[i] = *p++;
        /* Replace only the two virtual pointers from the Lean fixture. */
        for (unsigned i = 0; i < 8; i++) {
            s[8+i] = (byte)((word)m >> (8*i));
            s[16+i] = (byte)((word)a >> (8*i));
        }
        discv5_on_whoareyou(s);
        for (unsigned i = 0; i < sizeof m; i++)
            if (m[i] != *p++) return 10*k + (i < 200112 ? 1 : i < 233136 ? 2 : 3);
        for (unsigned i = 0; i < sizeof a; i++)
            if (a[i] != *p++) return 10*k + (i < 24 ? 4 : i < 80 ? 5 : 6);
    }
    return p == stop ? 0 : 91;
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
