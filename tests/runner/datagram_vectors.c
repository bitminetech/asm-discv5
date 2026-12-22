typedef unsigned char byte;
typedef unsigned long long word;
extern void discv5_on_datagram(byte *, const byte *);
extern void discv5_on_message_packet(byte *);
extern void discv5_on_whoareyou(byte *);
extern void discv5_on_handshake(byte *);
extern const byte cases[], stop[];
__asm__(".section .rodata\n.balign 8\ncases:\n.incbin \"Datagram.bin\"\nstop:\n.text\n");

struct context {
    _Alignas(16) byte state[245392];
    _Alignas(16) byte scratch[65536];
    _Alignas(16) byte actions[32768];
};

static struct context actual, expected;

static void put(byte *p, word x) {
    for (unsigned i = 0; i < 8; i++) p[i] = (byte)(x >> (8*i));
}

static void copy(byte *d, const byte *s, unsigned size) {
    for (unsigned i = 0; i < size; i++) d[i] = s[i];
}

static int same(const byte *a, const byte *b, unsigned size) {
    for (unsigned i = 0; i < size; i++) if (a[i] != b[i]) return 0;
    return 1;
}

static void start(struct context *ctx, const byte *id) {
    for (unsigned i = 0; i < sizeof *ctx; i++) ((byte *)ctx)[i] = 0;
    copy(ctx->state+72, id, 32);
    put(ctx->scratch, sizeof ctx->scratch);
    put(ctx->scratch+8, (word)ctx->state);
    put(ctx->scratch+16, (word)ctx->actions);
    put(ctx->scratch+24, 100);
    put(ctx->state+152, 100);
    put(ctx->actions, sizeof ctx->actions);
    put(ctx->actions+8, 24);
}

static int check(void) {
    const byte *p = cases;
    unsigned seen = 0;
    for (unsigned k = 0; k < 16; k++, p += 3776) {
        const byte *id = p+8, *from = id+32, *event = from+32;
        const byte *in = event+1336, *header = in+1304;
        start(&actual, id);
        start(&expected, id);
        discv5_on_datagram(actual.scratch, event);
        if (!same(actual.scratch+32, from, 32)) return 10*k+1;
        if (!same(actual.scratch+8080, in, 1304)) return 10*k+2;
        /* Invoke the real child with scratch prepared from the Lean decode. */
        byte *s = expected.scratch;
        copy(s+32, from, 32);
        copy(s+8080, in, 1304);
        if (*p < 3) {
            copy(s+136, header, 1064);
            put(s+5472, 1304);
            put(s+5480, 24);
            if (!same(actual.scratch+136, header, 1064)) return 10*k+3;
        }
        switch (*p) {
        case 0: discv5_on_message_packet(s); break;
        case 1: discv5_on_whoareyou(s); break;
        case 2: discv5_on_handshake(s); break;
        case 3: break;
        default: return 201;
        }
        seen |= 1u << *p;
        if (!same(actual.state, expected.state, sizeof actual.state)) return 10*k+4;
        if (!same(actual.actions, expected.actions, sizeof actual.actions)) return 10*k+5;
        if (!same(actual.scratch+5472, s+5472, 1304)) return 10*k+6;
    }
    return p == stop && seen == 15 ? 0 : 202;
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
