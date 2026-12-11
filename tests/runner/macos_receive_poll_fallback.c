#include <assert.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/select.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

extern uint64_t discv5_shell_receive(uint64_t *, const uint64_t *, void *);

static atomic_int queue;
static atomic_int in_select;
static int cancel_type;
static struct rlimit original;
static int (*system_poll)(struct pollfd *, nfds_t, int);
static int (*system_select)(int, fd_set *, fd_set *, fd_set *, struct timeval *);

int select_hook(int, fd_set *, fd_set *, fd_set *, struct timeval *) __asm("_select$DARWIN_EXTSN");

int select_hook(int n, fd_set *rd, fd_set *wr, fd_set *ex, struct timeval *timeout) {
    assert(n == atomic_load(&queue) + 1 && rd && !wr && !ex && !timeout);
    atomic_store(&in_select, 1);
    return system_select(n, rd, wr, ex, timeout);
}

int poll(struct pollfd *fds, nfds_t n, int timeout) {
    assert(n == 2 && timeout == -1);
    queue = fds[1].fd;
    assert(queue > 1024);
    struct rlimit lower = original;
    lower.rlim_cur = 64;
    assert(setrlimit(RLIMIT_NOFILE, &lower) == 0);
    int rc = system_poll(fds, n, timeout);
    assert(rc == 1 && fds[0].revents == 0 && fds[1].revents == POLLNVAL);
    assert(setrlimit(RLIMIT_NOFILE, &original) == 0);
    return rc;
}

static uint64_t now_ms(void) {
    return clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) / UINT64_C(1000000);
}

static void *cancel_case(void *opaque) {
    assert(pthread_setcanceltype(cancel_type, NULL) == 0);
    uint64_t deadline = now_ms() + 10000;
    uint64_t event[168];
    discv5_shell_receive(opaque, &deadline, event);
    assert(!"canceled receive returned");
    return NULL;
}

int main(void) {
    assert(getrlimit(RLIMIT_NOFILE, &original) == 0);
    struct rlimit inherited = original;
    if (original.rlim_cur < 1200) {
        assert(original.rlim_max >= 1200);
        original.rlim_cur = 1200;
        assert(setrlimit(RLIMIT_NOFILE, &original) == 0);
    }
    system_poll = dlsym(RTLD_NEXT, "poll");
    system_select = dlsym(RTLD_NEXT, "select$DARWIN_EXTSN");
    assert(system_poll && system_select);
    int socket_fd = socket(AF_INET, SOCK_DGRAM, 0);
    assert(socket_fd >= 0);
    uint64_t context = socket_fd;
    int fillers[1050];
    for (unsigned i = 0; i < sizeof fillers / sizeof fillers[0]; ++i) {
        fillers[i] = open("/dev/null", O_RDONLY);
        assert(fillers[i] >= 0);
    }
    uint64_t deadline = now_ms() + 200;
    uint64_t event[168];
    memset(event, 0xa5, sizeof event);
    assert(discv5_shell_receive(&context, &deadline, event) == 0);
    assert(event[0] == 24 && event[1] == 8 && event[2] == 0);
    assert(event[3] == UINT64_C(0xa5a5a5a5a5a5a5a5));
    assert(fcntl(queue, F_GETFD) == -1 && errno == EBADF);
    uint64_t observed = now_ms();
    assert(observed >= deadline);
    assert(atomic_load(&in_select));
    printf("fd=%d: genuine POLLNVAL fallback returned at deadline, lateness=%llu ms\n",
        atomic_load(&queue), (unsigned long long)(observed - deadline));
    for (int mode = 0; mode < 2; ++mode) {
        cancel_type = mode ? PTHREAD_CANCEL_ASYNCHRONOUS : PTHREAD_CANCEL_DEFERRED;
        atomic_store(&in_select, 0);
        pthread_t thread;
        assert(pthread_create(&thread, NULL, cancel_case, &context) == 0);
        for (unsigned i = 0; i < 1000 && !atomic_load(&in_select); ++i)
            usleep(1000);
        assert(atomic_load(&in_select));
        assert(pthread_cancel(thread) == 0);
        void *result;
        assert(pthread_join(thread, &result) == 0 && result == PTHREAD_CANCELED);
        assert(fcntl(atomic_load(&queue), F_GETFD) == -1 && errno == EBADF);
    }
    for (unsigned i = 0; i < sizeof fillers / sizeof fillers[0]; ++i)
        assert(close(fillers[i]) == 0);
    assert(close(socket_fd) == 0);
    assert(setrlimit(RLIMIT_NOFILE, &inherited) == 0);
    puts("deferred and asynchronous fallback select cancellation: pass");
}
