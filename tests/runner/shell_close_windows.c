/* Link the Windows assembly with controlled outcomes at the Winsock boundary. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

CORE_ABI uint64_t discv5_shell_close(void *context);

static const uint64_t live_socket = 0x123456789abcdef0;
static int close_result, cleanup_result, calls;
static uint64_t argument;
static uint64_t *observed;
static int ordered;

int closesocket(uint64_t socket) {
    argument = socket;
    ordered &= calls == 0 && observed[0] == socket && observed[2] == 1;
    calls = 1;
    return close_result;
}

int WSACleanup(void) {
    ordered &= calls < 2 && observed[0] == UINT64_MAX && observed[2] == 1;
    calls |= 2;
    return cleanup_result;
}

struct vector {
    const char *name;
    uint64_t socket, started;
    int close_result, cleanup_result, calls;
    uint64_t final_socket, final_started;
};

static int check(const struct vector *test) {
    uint64_t context[8] = {test->socket, 6, test->started, 77, 78, 79, 80, 81};
    uint64_t expected[8];
    memcpy(expected, context, sizeof expected);
    expected[0] = test->final_socket;
    expected[2] = test->final_started;
    observed = context;
    close_result = test->close_result;
    cleanup_result = test->cleanup_result;
    calls = 0;
    ordered = 1;
    if (discv5_shell_close(context) != 0 || !ordered || calls != test->calls ||
        (calls & 1 && argument != test->socket) || memcmp(context, expected, sizeof expected)) {
        fprintf(stderr, "%s: wrong Windows close outcome or call sequence\n", test->name);
        return 1;
    }
    calls = 0;
    if (discv5_shell_close(context) != 0 || calls || memcmp(context, expected, sizeof expected)) {
        fprintf(stderr, "%s: repeated close changed the outcome\n", test->name);
        return 1;
    }
    return 0;
}

int main(void) {
    const struct vector tests[] = {
        {"already released", UINT64_MAX, 0, 0, 0, 0, UINT64_MAX, 0},
        {"socket and reference released", live_socket, 1, 0, 0, 3, UINT64_MAX, 0},
        {"socket unresolved", live_socket, 1, -1, 0, 1, live_socket, 2},
        {"socket released, reference unresolved", live_socket, 1, 0, -1, 3, UINT64_MAX, 3},
        {"reference only released", UINT64_MAX, 1, 0, 0, 2, UINT64_MAX, 0},
        {"reference only unresolved", UINT64_MAX, 1, 0, -1, 2, UINT64_MAX, 3},
    };
    for (size_t i = 0; i < sizeof tests / sizeof tests[0]; i++)
        if (check(&tests[i]))
            return 1;
    return 0;
}
