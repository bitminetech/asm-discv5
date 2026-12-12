/* Exercise Open with native Winsock or a controlled native-ABI boundary. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

CORE_ABI uint64_t discv5_shell_open(const void *endpoint, void *context, void *event);
CORE_ABI uint64_t discv5_shell_close(void *context);

struct endpoint {
    uint64_t port, family;
    unsigned char address[16];
};

struct event {
    uint64_t size, kind, error;
    struct endpoint bound;
};

static struct endpoint loopback(uint64_t family) {
    struct endpoint endpoint = {.family = family};
    if (family == 4) {
        endpoint.address[0] = 127;
        endpoint.address[3] = 1;
    } else {
        endpoint.address[15] = 1;
    }
    return endpoint;
}

#ifdef DISCV5_TEST_REAL_WINSOCK
#include <winsock2.h>
#include <ws2tcpip.h>

static int check(uint64_t family) {
    struct endpoint endpoint = loopback(family);
    uint64_t context[8] = {0};
    struct event event;
    DWORD timeout = 500;
    char byte;
    int only_v6 = 1, length = sizeof only_v6;
    int ok = discv5_shell_open(&endpoint, context, &event) == 0 &&
             event.size == sizeof event && event.kind == 6 && event.error == 0 &&
             event.bound.family == family && event.bound.port > 0 && event.bound.port <= 65535 &&
             memcmp(endpoint.address, event.bound.address, sizeof endpoint.address) == 0 &&
             context[0] != UINT64_MAX && context[1] == family && context[2] == 1;
    if (ok) {
        SOCKET handle = context[0];
        ok = (family == 4 || (getsockopt(handle, IPPROTO_IPV6, IPV6_V6ONLY,
                                       (char *)&only_v6, &length) == 0 && only_v6 == 0)) &&
             setsockopt(handle, SOL_SOCKET, SO_RCVTIMEO, (const char *)&timeout, sizeof timeout) == 0 &&
             recvfrom(handle, &byte, 1, 0, NULL, NULL) == SOCKET_ERROR &&
             WSAGetLastError() == WSAEWOULDBLOCK;
    }
    if (discv5_shell_close(context) != 0 || context[0] != UINT64_MAX || context[2] != 0)
        ok = 0;
    if (!ok)
        fprintf(stderr, "IPv%u: wrong bound endpoint, mode or lifecycle\n", (unsigned)family);
    return !ok;
}

int main(void) {
    return check(4) | check(6);
}

#else

static const uint64_t handle = UINT64_C(0xfedcba9876543210);
static const int setup_error = 10050;

struct vector {
    const char *calls;
    unsigned family;
    char failed;
    int close_fails, cleanup_fails, error;
    uint64_t lifecycle;
};

static const struct vector *vector;
static const char *next;
static const uint64_t *observed;
static int valid;

static void call(char operation) {
    if (*next == operation)
        ++next;
    else
        valid = 0;
    valid &= observed[0] == UINT64_MAX;
    valid &= observed[2] == (operation != 'W');
}

int WSAStartup(uint16_t requested, uint16_t *data) {
    call('W');
    valid &= requested == 0x0202;
    if (vector->failed == 'W')
        return vector->error;
    *data = vector->failed == 'V' ? 0x0101 : 0x0202;
    return 0;
}

uint64_t socket(int family, int type, int protocol) {
    call('S');
    valid &= family == (vector->family == 4 ? 2 : 23) && type == 2 && protocol == 0;
    return vector->failed == 'S' ? UINT64_MAX : handle;
}

int setsockopt(uint64_t socket, int level, int name, const char *value, int length) {
    unsigned char zero[4] = {0};
    call('O');
    valid &= socket == handle && level == 41 && name == 27 && length == 4 &&
             memcmp(value, zero, sizeof zero) == 0;
    return vector->failed == 'O' ? -1 : 0;
}

int ioctlsocket(uint64_t socket, long command, unsigned long *arg) {
    call('I');
    valid &= socket == handle && (uint32_t)command == UINT32_C(0x8004667e) && *arg == 1;
    return vector->failed == 'I' ? -1 : 0;
}

static const unsigned char ipv4[16] = {2, 0, 0, 0, 127, 0, 0, 1};
static const unsigned char ipv6[28] = {23, 0, [23] = 1};

int bind(uint64_t socket, const void *address, int length) {
    const void *expected = vector->family == 4 ? ipv4 : ipv6;
    const int extent = vector->family == 4 ? sizeof ipv4 : sizeof ipv6;
    call('B');
    valid &= socket == handle && length == extent && memcmp(address, expected, extent) == 0;
    return vector->failed == 'B' ? -1 : 0;
}

int getsockname(uint64_t socket, unsigned char *address, int *length) {
    const void *result = vector->family == 4 ? ipv4 : ipv6;
    const int extent = vector->family == 4 ? sizeof ipv4 : sizeof ipv6;
    call('N');
    valid &= socket == handle && *length == 128;
    if (vector->failed == 'N')
        return -1;
    memcpy(address, result, extent);
    address[2] = 0x12;
    address[3] = 0x34;
    *length = extent;
    return 0;
}

int WSAGetLastError(void) {
    call('E');
    return setup_error;
}

int closesocket(uint64_t socket) {
    call('C');
    valid &= socket == handle;
    return vector->close_fails ? -1 : 0;
}

int WSACleanup(void) {
    call('T');
    return vector->cleanup_fails ? -1 : 0;
}

static int check(const struct vector *test) {
    const struct endpoint endpoint = loopback(test->family);
    struct {
        struct event value;
        uint64_t sentinel;
    } event;
    struct event expected = {.size = sizeof expected, .kind = 6, .error = test->error};
    const uint64_t expected_context[8] = {
        test->lifecycle == 1 || test->lifecycle == 2 ? handle : UINT64_MAX,
        test->family, test->lifecycle, 73, 74, 75, 76, 77
    };
    uint64_t context[8] = {70, 71, 72, 73, 74, 75, 76, 77};
    if (test->error == 0) {
        expected.bound = endpoint;
        expected.bound.port = 0x1234;
    }
    memset(&event, 0xa5, sizeof event);
    event.sentinel = 81;
    vector = test;
    next = test->calls;
    observed = context;
    valid = 1;
    if (discv5_shell_open(&endpoint, context, &event.value) != 0 || !valid || *next ||
        memcmp(context, expected_context, sizeof context) ||
        memcmp(&event.value, &expected, sizeof expected) || event.sentinel != 81) {
        fprintf(stderr, "%s (failure %c, lifecycle %u): wrong Open call sequence or result\n",
                test->calls, test->failed ? test->failed : '-', (unsigned)test->lifecycle);
        return 1;
    }
    return 0;
}

int main(void) {
    const struct vector tests[] = {
        {"",            9, 0,   0, 0, 10047, 0},
        {"W",           4, 'W', 0, 0, 10091, 0},
        {"WT",          4, 'V', 0, 0, 10092, 0},
        {"WT",          4, 'V', 0, 1, 10092, 3},
        {"WSET",        4, 'S', 0, 0, setup_error, 0},
        {"WSET",        4, 'S', 0, 1, setup_error, 3},
        {"WSOECT",      6, 'O', 0, 0, setup_error, 0},
        {"WSIECT",      4, 'I', 0, 0, setup_error, 0},
        {"WSOIECT",     6, 'I', 0, 0, setup_error, 0},
        {"WSOIEC",      6, 'I', 1, 0, setup_error, 2},
        {"WSOIECT",     6, 'I', 0, 1, setup_error, 3},
        {"WSIBECT",     4, 'B', 0, 0, setup_error, 0},
        {"WSOIBNECT",   6, 'N', 0, 0, setup_error, 0},
        {"WSIBN",       4, 0,   0, 0, 0, 1},
        {"WSOIBN",      6, 0,   0, 0, 0, 1},
    };
    for (size_t i = 0; i < sizeof tests / sizeof tests[0]; i++)
        if (check(&tests[i]))
            return 1;
    return 0;
}
#endif
