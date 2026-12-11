#define WIN32_LEAN_AND_MEAN
#define FD_SETSIZE 1
#define _WIN32_WINNT 0x0A00
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <inttypes.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

_Static_assert(sizeof(fd_set) == 16 && offsetof(fd_set, fd_array) == 8, "Windows readfds layout");
_Static_assert(sizeof(struct timeval) == 8 && offsetof(struct timeval, tv_usec) == 4, "TIMEVAL layout");

static void check(int ok, const char *operation) {
    if (!ok) {
        fprintf(stderr, "%s: Win32 %lu / Winsock %d\n", operation, GetLastError(), WSAGetLastError());
        exit(EXIT_FAILURE);
    }
}

static SOCKET bind_loopback(struct sockaddr_in *address) {
    SOCKET socket_fd = socket(AF_INET, SOCK_DGRAM, IPPROTO_UDP);
    check(socket_fd != INVALID_SOCKET, "socket");
    *address = (struct sockaddr_in){0};
    address->sin_family = AF_INET;
    address->sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    check(bind(socket_fd, (struct sockaddr *)address, sizeof *address) == 0, "bind");
    int len = sizeof *address;
    check(getsockname(socket_fd, (struct sockaddr *)address, &len) == 0, "getsockname");
    return socket_fd;
}

static void query_clock(void) {
    DWORD adjustment, tick;
    BOOL disabled;
    check(GetSystemTimeAdjustment(&adjustment, &tick, &disabled), "GetSystemTimeAdjustment");
    printf("nominal-tick-100ns=%lu\n", tick);

    HMODULE kernelbase = GetModuleHandleW(L"KernelBase.dll");
    check(kernelbase != NULL, "GetModuleHandleW KernelBase");
    FARPROC routine = GetProcAddress(kernelbase, "GetTickCount64");
    check(routine != NULL, "GetProcAddress GetTickCount64");
    uintptr_t entry = (uintptr_t)routine;
    MEMORY_BASIC_INFORMATION region;
    check(VirtualQuery((const void *)entry, &region, sizeof region) == sizeof region, "VirtualQuery");
    size_t capacity = (uintptr_t)region.BaseAddress + region.RegionSize - entry;
    check(region.State == MEM_COMMIT && capacity >= 64, "GetTickCount64 code range");
    const unsigned char *bytes = (const unsigned char *)entry;
    printf("KernelBase.GetTickCount64 entry offset %#" PRIxPTR ", first64=", entry - (uintptr_t)kernelbase);
    for (int i = 0; i < 64; ++i) printf("%02x", bytes[i]);
    putchar('\n');
}

typedef VOID (WINAPI *precise_time_fn)(PULONGLONG);

static void finite_wait(SOCKET socket_fd, long milliseconds, precise_time_fn precise_time) {
    uint64_t min_tick = UINT64_MAX, min_precise = UINT64_MAX;
    for (int i = 0; i < 16; ++i) {
        fd_set readfds = {.fd_count = 1, .fd_array = {socket_fd}};
        struct timeval timeout = {milliseconds / 1000, milliseconds % 1000 * 1000};
        ULONGLONG before, after;
        precise_time(&before);
        ULONGLONG tick_before = GetTickCount64();
        check(select(0, &readfds, NULL, NULL, &timeout) == 0 && readfds.fd_count == 0,
              "finite idle select");
        ULONGLONG tick_after = GetTickCount64();
        precise_time(&after);
        uint64_t tick = tick_after - tick_before, precise = after - before;
        if (tick < min_tick) min_tick = tick;
        if (precise < min_precise) min_precise = precise;
    }
    printf("timeout=%ldms min-tick=%" PRIu64 "ms min-unbiased-100ns=%" PRIu64 "\n",
           milliseconds, min_tick, min_precise);
    if (milliseconds == 33) check(min_tick > 0, "guarded wait made clock progress");
}

struct wake {
    SOCKET sender;
    struct sockaddr_in address;
};

static DWORD WINAPI send_later(void *opaque) {
    struct wake *wake = opaque;
    Sleep(50);
    check(sendto(wake->sender, "", 0, 0, (struct sockaddr *)&wake->address,
                 sizeof wake->address) == 0, "send zero UDP");
    return 0;
}

static void wide_wait(SOCKET socket_fd, struct wake *wake, long seconds, long microseconds) {
    struct timeval timeout = {seconds, microseconds};
    fd_set readfds = {.fd_count = 1, .fd_array = {socket_fd}};
    HANDLE thread = CreateThread(NULL, 0, send_later, wake, 0, NULL);
    check(thread != NULL, "CreateThread");
    int ready = select(0, &readfds, NULL, NULL, &timeout);
    check(ready == 1 && readfds.fd_count == 1 && readfds.fd_array[0] == socket_fd,
          "wide select wakes on UDP");
    char payload;
    check(recvfrom(socket_fd, &payload, 1, 0, NULL, NULL) == 0, "receive zero UDP");
    check(WaitForSingleObject(thread, INFINITE) == WAIT_OBJECT_0, "join sender");
    CloseHandle(thread);
    printf("timeout={%ld,%ld} selected and received zero UDP\n", seconds, microseconds);
}

int main(void) {
    WSADATA winsock;
    check(WSAStartup(MAKEWORD(2, 2), &winsock) == 0, "WSAStartup");
    query_clock();
    struct sockaddr_in destination, sender;
    SOCKET input = bind_loopback(&destination);
    struct wake wake = {bind_loopback(&sender), destination};
    HMODULE kernelbase = GetModuleHandleW(L"KernelBase.dll");
    precise_time_fn precise_time = (precise_time_fn)(uintptr_t)
        GetProcAddress(kernelbase, "QueryUnbiasedInterruptTimePrecise");
    check(precise_time != NULL, "GetProcAddress QueryUnbiasedInterruptTimePrecise");
    finite_wait(input, 1, precise_time);
    finite_wait(input, 17, precise_time);
    finite_wait(input, 33, precise_time);
    wide_wait(input, &wake, 4294967, 296000); /* 2^32 milliseconds */
    wide_wait(input, &wake, LONG_MAX, 999000);
    closesocket(wake.sender);
    closesocket(input);
    WSACleanup();
}
