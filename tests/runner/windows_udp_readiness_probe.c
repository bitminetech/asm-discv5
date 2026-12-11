#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <stdio.h>
#include <stdlib.h>

enum method { probe_poll, probe_select, probe_error };

static void check(int value, const char *operation) {
    if (!value) {
        fprintf(stderr, "%s: %d\n", operation, WSAGetLastError());
        exit(EXIT_FAILURE);
    }
}

static void run(enum method method, int send_datagram) {
    SOCKET target = socket(AF_INET, SOCK_DGRAM, IPPROTO_UDP);
    SOCKET input = socket(AF_INET, SOCK_DGRAM, IPPROTO_UDP);
    check(target != INVALID_SOCKET && input != INVALID_SOCKET, "socket");
    struct sockaddr_in address = {0};
    address.sin_family = AF_INET;
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    check(bind(target, (struct sockaddr *)&address, sizeof address) == 0, "bind target");
    int address_len = sizeof address;
    check(getsockname(target, (struct sockaddr *)&address, &address_len) == 0, "getsockname");

    struct sockaddr_in receiver = {0};
    receiver.sin_family = AF_INET;
    receiver.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    check(bind(input, (struct sockaddr *)&receiver, sizeof receiver) == 0, "bind input");
    address_len = sizeof receiver;
    check(getsockname(input, (struct sockaddr *)&receiver, &address_len) == 0, "getsockname input");
    if (send_datagram) {
        check(sendto(target, "", 0, 0, (struct sockaddr *)&receiver, sizeof receiver) == 0,
              "send zero UDP");
    } else {
        check(closesocket(target) == 0, "close target");
        target = INVALID_SOCKET;
        check(sendto(input, "x", 1, 0, (struct sockaddr *)&address, sizeof address) == 1,
              "send to closed UDP port");
    }

    int result, returned_flags = 0;
    if (method == probe_select) {
        fd_set readers;
        FD_ZERO(&readers);
        FD_SET(input, &readers);
        struct timeval timeout = {1, 0};
        result = select(0, &readers, NULL, NULL, &timeout);
        returned_flags = FD_ISSET(input, &readers);
    } else {
        WSAPOLLFD pollfd = {.fd = input, .events = POLLRDNORM};
        result = WSAPoll(&pollfd, 1, 1000);
        returned_flags = pollfd.revents;
    }
    int wait_error = result == SOCKET_ERROR ? WSAGetLastError() : 0;
    int socket_error = 0, socket_error_result = 0;
    if (method == probe_error) {
        int size = sizeof socket_error;
        socket_error_result = getsockopt(input, SOL_SOCKET, SO_ERROR, (char *)&socket_error, &size);
    }
    u_long nonblocking = 1;
    check(ioctlsocket(input, FIONBIO, &nonblocking) == 0, "nonblocking for observation");
    char payload[4];
    int count = recvfrom(input, payload, sizeof payload, 0, NULL, NULL);
    int receive_error = count == SOCKET_ERROR ? WSAGetLastError() : 0;
    printf("method=%d datagram=%d wait=%d flags=%#x wait_error=%d so_result=%d so_error=%d receive=%d receive_error=%d\n",
           method, send_datagram, result, returned_flags, wait_error, socket_error_result,
           socket_error, count, receive_error);
    closesocket(input);
    if (target != INVALID_SOCKET) closesocket(target);
}

int main(void) {
    WSADATA winsock;
    check(WSAStartup(MAKEWORD(2, 2), &winsock) == 0, "WSAStartup");
    for (int method = probe_poll; method <= probe_error; ++method) {
        run((enum method)method, 1);
        run((enum method)method, 0);
    }
    WSACleanup();
}
