/* Exercise Receive with controlled Windows clock and Winsock results. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

CORE_ABI uint64_t discv5_shell_receive(const void *, const uint64_t *, void *);

struct vector {
    const char *calls;
    uint64_t deadline, before, after;
    int timeout, poll, receive, error;
    uint64_t idle_error;
};

static const struct vector *vector;
static const char *next;
static int valid;
static unsigned clocks;
static const uint64_t handle = UINT64_C(0xfedcba9876543210);

static void record(char operation) {
    if (*next == operation)
        ++next;
    else
        valid = 0;
}

void QueryInterruptTimePrecise(uint64_t *out) {
    record('C');
    *out = (clocks++ == 0 ? vector->before : vector->after) * 10000;
}

struct pollfd {
    uint64_t socket;
    int16_t events, revents;
};

int WSAPoll(struct pollfd *poll, unsigned long count, int timeout) {
    record('P');
    valid &= poll->socket == handle && poll->events == 0x0100 &&
             count == 1 && timeout == vector->timeout;
    poll->revents = vector->poll > 0 ? 1 : 0; /* error-only notification */
    return vector->poll;
}

int recvfrom(uint64_t socket, unsigned char *buffer, int capacity, int flags,
             unsigned char *address, int *address_length) {
    static const unsigned char source[16] = {2, 0, 0x12, 0x34, 127, 0, 0, 1};
    record('R');
    valid &= socket == handle && capacity == 1280 && flags == 0 && *address_length == 128;
    if (vector->receive >= 0) {
        memcpy(address, source, sizeof source);
        *address_length = sizeof source;
        memset(buffer, 0x3c, (size_t)vector->receive);
    } else if (vector->error == 10040) {
        memset(buffer, 0x3c, 1280); /* Oversized UDP payload prefix. */
    }
    return vector->receive;
}

int WSAGetLastError(void) {
    record('E');
    return vector->error;
}

static int check(const struct vector *test) {
    const uint64_t original[8] = {handle, 4, 1, 73, 74, 75, 76, 77};
    uint64_t deadline = test->deadline;
    uint64_t context[8];
    uint64_t event[168];
    unsigned char *bytes = (unsigned char *)event;
    memcpy(context, original, sizeof context);
    memset(event, 0xa5, sizeof event);
    vector = test;
    next = test->calls;
    valid = 1;
    clocks = 0;
    int ok = discv5_shell_receive(context, &deadline, event) == 0 &&
             valid && !*next && deadline == test->deadline &&
             memcmp(context, original, sizeof context) == 0 &&
             event[167] == UINT64_C(0xa5a5a5a5a5a5a5a5);
    if (test->poll > 0 && test->receive >= 0) {
        static const unsigned char ip[16] = {127, 0, 0, 1};
        const size_t length = (size_t)test->receive;
        ok &= event[0] == ((56 + length + 7) & ~(size_t)7) && event[1] == 1 &&
              event[2] == 0x1234 && event[3] == 4 &&
              memcmp(bytes + 32, ip, sizeof ip) == 0 && event[6] == length;
        for (size_t i = 0; i < length; ++i)
            ok &= bytes[56 + i] == 0x3c;
        for (size_t i = 56 + length; i < ((56 + length + 7) & ~(size_t)7); ++i)
            ok &= bytes[i] == 0;
    } else {
        ok &= event[0] == 24 && event[1] == 8 && event[2] == test->idle_error;
        if (test->error == 10040)
            ok &= bytes[56] == 0x3c && bytes[1335] == 0x3c;
    }
    if (!ok)
        fprintf(stderr, "Wrong Receive outcome for %s at deadline %llu\n",
                test->calls, (unsigned long long)test->deadline);
    return !ok;
}

int main(void) {
    static const struct vector tests[] = {
        {"CP",    0,          0,  0, 0,          0,  0,     0,     0},
        {"CP",    8,          9,  0, 0,          0,  0,     0,     0},
        {"CPC",   10,         9, 10, 1,          0,  0,     0,     0},
        {"CPC",   10,         9,  9, 1,          0,  0,     0,  1237},
        {"CPC",   10,         9,  0, 1,          0,  0,     0,  1237},
        {"CPC",   UINT64_MAX, 9, 10, 2147483647, 0,  0,     0,  1237},
        {"CPE",   10,         9,  0, 1,         -1,  0, 10050, 10050},
        {"CPRE",  10,         9,  0, 1,          1, -1, 10035, 10035},
        {"CPRE",  10,         9,  0, 1,          1, -1, 10040, 10040},
        {"CPRE",  10,         9,  0, 1,          1, -1, 10054, 10054},
        {"CPR",   10,         9,  0, 1,          1,  0,     0,     0},
        {"CPR",   10,        10,  0, 0,          1,  5,     0,     0},
    };
    for (size_t i = 0; i < sizeof tests / sizeof tests[0]; ++i)
        if (check(&tests[i]))
            return 1;
    return 0;
}
