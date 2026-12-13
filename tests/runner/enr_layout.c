/*
 * Exercise alternative ENR ByteList layouts using the standard vector corpus.
 * This separate executable reuses the vector reader and ABI harness without
 * changing the deployment runner used by the existing artifact bindings.
 */
#define main discv5_vector_main
#include "runner.c"
#undef main

static int bytes_are(const uint8_t *values, size_t count, uint8_t value) {
    for (size_t i = 0; i < count; i++)
        if (values[i] != value) return 0;
    return 1;
}

static int case_enr_layout(cursor *c, const char *name) {
    blob rec = take_blob(c);
    uint64_t want = take64(c);
    const uint8_t *fields = NULL;
    blob pairs = {0, 0};
    if (want == DISCV5_OK) {
        fields = take(c, 136);
        pairs = take_blob(c);
    }
    int ok = 1;
    static const size_t offsets[] = {24, 25, 31, 32, 256};
    for (size_t i = 0; i < sizeof offsets / sizeof offsets[0]; i++) {
        size_t offset = offsets[i];
        for (int small = 0; small < 2; small++) {
            input r = in_bytes(rec.p, 0, offset + (size_t)rec.n);
            wr64(r.p, r.n);
            wr64(r.p + 8, offset);
            wr64(r.p + 16, rec.n);
            if (rec.n) memcpy(r.p + offset, rec.p, (size_t)rec.n);
            memcpy(r.copy, r.p, r.n);

            output s = out_sized(DISCV5_ENR_SCRATCH - small), e = out_new(DISCV5_ENR_SIZE);
            uint64_t status = CALL(F_ENR_DECODE, r.p, s.p, e.p);
            ok &= out_guards(&e) && out_guards(&s) && rd64(s.p) == s.n;
            if (small) {
                ok &= status == DISCV5_BUFFER_TOO_SMALL;
                ok &= bytes_are(e.p, e.n, FILL) && bytes_are(s.p + 8, s.n - 8, FILL);
            } else {
                ok &= status == want;
                if (status == DISCV5_OK && want == DISCV5_OK) {
                    size_t used = 136 + (size_t)pairs.n;
                    ok &= used <= e.n && memcmp(e.p, fields, 136) == 0 &&
                          memcmp(e.p + 136, pairs.p, (size_t)pairs.n) == 0 &&
                          bytes_are(e.p + used, e.n - used, 0);
                }
            }
            ok &= in_done(&r);
            out_free(&s);
            out_free(&e);
        }
    }
    return note(F_ENR_DECODE, ok, c->name, name);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: enr-layout-test ENR_VECTOR_FILE\n");
        return 2;
    }
    size_t len = 0;
    uint8_t *data = read_file(argv[1], &len);
    if (!data) {
        fprintf(stderr, "%s: cannot read\n", argv[1]);
        return 2;
    }
    cursor c = {data, data + len, argv[1]};
    if (memcmp(take(&c, 8), "DISCV5V1", 8) != 0) {
        fprintf(stderr, "%s: wrong magic\n", argv[1]);
        free(data);
        return 2;
    }
    uint64_t count = take64(&c);
    for (uint64_t k = 0; k < count; k++) {
        if (take64(&c) != 1) {
            fprintf(stderr, "%s: expected an ENR vector\n", argv[1]);
            free(data);
            return 2;
        }
        blob name = take_blob(&c);
        char label[256];
        snprintf(label, sizeof label, "%.*s", (int)(name.n < 255 ? name.n : 255), (const char *)name.p);
        case_enr_layout(&c, label);
    }
    if (c.p != c.end) {
        fprintf(stderr, "%s: bytes left after the last ENR vector\n", argv[1]);
        free(data);
        return 2;
    }
    free(data);
    int failed = fn_bad[F_ENR_DECODE] || abi_fault[F_ENR_DECODE] || stack_peak[F_ENR_DECODE] > STACK_CAP;
    printf("%s %s payload layout: %llu cases\n", failed ? "FAIL" : "PASS", fn_name[F_ENR_DECODE],
           (unsigned long long)count);
    return failed;
}
