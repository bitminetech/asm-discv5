#include <arpa/inet.h>
#include <assert.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <mach/mach_time.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/event.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

extern uint64_t discv5_shell_receive(uint64_t *, const uint64_t *, void *);

static int (*native_poll)(struct pollfd *, nfds_t, int);
static atomic_int timed_queue;
static atomic_int registering_queue;
static atomic_int native_queue_error;
static atomic_int outer_cleanup_calls;
static atomic_int cancellation_type;
static atomic_uint_fast64_t submitted_tick;

int poll(struct pollfd *fds, nfds_t n, int timeout) {
    assert(native_poll != NULL);
    if (n == 2) {
        assert(timeout == -1 && fds[0].events == POLLIN && fds[1].events == POLLIN);
        assert(fds[1].fd >= 0);
        atomic_store(&timed_queue, fds[1].fd);
    } else {
        assert(n == 1 && (timeout == 0 || timeout == -1));
    }
    return native_poll(fds, n, timeout);
}

int kevent64(int q, const struct kevent64_s *changes, int nchanges,
        struct kevent64_s *events, int nevents, unsigned int flags, const struct timespec *timeout) {
    int (*native_kevent)(int, const struct kevent64_s *, int, struct kevent64_s *, int,
         unsigned int, const struct timespec *) = dlsym(RTLD_NEXT, "kevent64");
    assert(native_kevent != NULL);
    assert(nchanges == 1 && nevents == 1 && flags == KEVENT_FLAG_IMMEDIATE && !timeout);
    assert(changes[0].ident == 1 && changes[0].filter == EVFILT_TIMER);
    assert(changes[0].flags == (EV_ADD | EV_ONESHOT | EV_RECEIPT));
    assert(changes[0].fflags == (NOTE_ABSOLUTE | NOTE_MACHTIME | NOTE_MACH_CONTINUOUS_TIME));
    assert(changes[0].udata == 0 && changes[0].ext[0] == 0 && changes[0].ext[1] == 0);
    atomic_store(&registering_queue, q);
    atomic_store(&submitted_tick, (uint64_t)changes[0].data);
    int err = atomic_load(&native_queue_error);
    if (!err) return native_kevent(q, changes, nchanges, events, nevents, flags, timeout);
    if (err < 0) {
        errno = -err;
        return -1;
    }
    /* Select the real failed-registration receipt shape in the accelerated path. */
    *events = changes[0];
    events[0].flags |= EV_ERROR;
    events[0].data = err;
    return 1;
}

static uint64_t milliseconds(void) {
    return clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) / UINT64_C(1000000);
}

static void idle(uint64_t *event, uint64_t err) {
    assert(event[0] == 24 && event[1] == 8 && event[2] == err);
    assert(event[3] == UINT64_C(0xa5a5a5a5a5a5a5a5));
}

static void gone(int fd) {
    assert(fd >= 0);
    assert(fcntl(fd, F_GETFD) == -1 && errno == EBADF);
}

static void outer_cleanup(void *unused) {
    (void)unused;
    atomic_fetch_add(&outer_cleanup_calls, 1);
}

static void *canceled_receive(void *arg) {
    uint64_t *socket_ctx = arg;
    uint64_t deadline = milliseconds() + UINT64_C(60000);
    uint64_t event[168];
    assert(pthread_setcanceltype(atomic_load(&cancellation_type), NULL) == 0);
    pthread_cleanup_push(outer_cleanup, NULL);
    discv5_shell_receive(socket_ctx, &deadline, event);
    pthread_cleanup_pop(0);
    return NULL;
}

static void interrupt_handler(int sig) {
    (void)sig;
}

static void *interrupted_receive(void *arg) {
    uint64_t *socket_ctx = arg;
    uint64_t deadline = milliseconds() + UINT64_C(60000);
    uint64_t event[168];
    memset(event, 0xa5, sizeof(event));
    assert(discv5_shell_receive(socket_ctx, &deadline, event) == 0);
    idle(event, EINTR);
    return NULL;
}

static int wait_until_polled(void) {
    for (int i = 0; i < 1000 && atomic_load(&timed_queue) < 0; ++i) usleep(1000);
    int fd = atomic_load(&timed_queue);
    assert(fd >= 0);
    return fd;
}

int main(void) {
    native_poll = dlsym(RTLD_NEXT, "poll");
    assert(native_poll != NULL);
    atomic_store(&timed_queue, -1);

    int rx = socket(AF_INET, SOCK_DGRAM, 0), tx = socket(AF_INET, SOCK_DGRAM, 0);
    assert(rx >= 0 && tx >= 0);
    struct sockaddr_in addr = { .sin_len = sizeof(addr), .sin_family = AF_INET,
        .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
    assert(bind(rx, (const struct sockaddr *)&addr, sizeof(addr)) == 0);
    socklen_t naddr = sizeof(addr);
    assert(getsockname(rx, (struct sockaddr *)&addr, &naddr) == 0);
    uint64_t context = (uint64_t)rx, event[168];
    memset(event, 0xa5, sizeof(event));

    struct __darwin_pthread_handler_rec *old_handler = pthread_self()->__cleanup_stack;
    uint64_t until = milliseconds() + 50;
    assert(discv5_shell_receive(&context, &until, event) == 0);
    assert(pthread_self()->__cleanup_stack == old_handler);
    int previous_cancel;
    assert(pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &previous_cancel) == 0);
    assert(previous_cancel == PTHREAD_CANCEL_ENABLE);
    assert(pthread_setcancelstate(previous_cancel, NULL) == 0);
    assert(milliseconds() >= until);
    assert(mach_continuous_time() >= atomic_load(&submitted_tick));
    idle(event, 0);
    gone(atomic_load(&timed_queue));

    assert(sendto(tx, "", 0, 0, (const struct sockaddr *)&addr, naddr) == 0);
    until = milliseconds() + UINT64_C(2147486000);
    assert(discv5_shell_receive(&context, &until, event) == 0);
    assert(event[0] == 56 && event[1] == 1 && event[6] == 0);
    assert(mach_continuous_time() < atomic_load(&submitted_tick));
    gone(atomic_load(&timed_queue));

    assert(sendto(tx, "", 0, 0, (const struct sockaddr *)&addr, naddr) == 0);
#ifdef __arm64__
    until = UINT64_C(6148914691236);
#else
    until = UINT64_C(18446744073709);
#endif
    assert(discv5_shell_receive(&context, &until, event) == 0);
    assert(event[0] == 56 && event[1] == 1 && event[6] == 0);
    assert(mach_continuous_time() < atomic_load(&submitted_tick));
    gone(atomic_load(&timed_queue));

    assert(sendto(tx, "xyz", 3, 0, (const struct sockaddr *)&addr, naddr) == 3);
    until = UINT64_MAX;
    assert(discv5_shell_receive(&context, &until, event) == 0);
    assert(event[0] == 64 && event[1] == 1 && event[6] == 3);
    assert(memcmp((char *)event + 56, "xyz\0\0\0\0\0", 8) == 0);

    memset(event, 0xa5, sizeof(event));
    until = milliseconds();
    assert(discv5_shell_receive(&context, &until, event) == 0);
    idle(event, 0);

    assert(pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &previous_cancel) == 0);
    assert(previous_cancel == PTHREAD_CANCEL_ENABLE);
    for (int error = -ENOMEM; error <= ENOMEM; error += 2 * ENOMEM) {
        atomic_store(&native_queue_error, error);
        until = milliseconds() + 1000;
        assert(discv5_shell_receive(&context, &until, event) == 0);
        idle(event, ENOMEM);
        gone(atomic_load(&registering_queue));
    }
    atomic_store(&native_queue_error, 0);
    assert(pthread_setcancelstate(PTHREAD_CANCEL_ENABLE, &previous_cancel) == 0);
    assert(previous_cancel == PTHREAD_CANCEL_DISABLE);

    struct rlimit saved, limit;
    assert(getrlimit(RLIMIT_NOFILE, &saved) == 0);
    limit = saved;
    limit.rlim_cur = 32;
    assert(setrlimit(RLIMIT_NOFILE, &limit) == 0);
    int fds[32], count = 0;
    while (count < 32 && (fds[count] = open("/dev/null", O_RDONLY)) >= 0) ++count;
    assert(count < 32 && errno == EMFILE);
    until = milliseconds() + 1000;
    assert(discv5_shell_receive(&context, &until, event) == 0);
    idle(event, EMFILE);
    while (count) assert(close(fds[--count]) == 0);
    assert(setrlimit(RLIMIT_NOFILE, &saved) == 0);

    atomic_store(&timed_queue, -1);
    pthread_t thread;
    struct sigaction action = { .sa_handler = interrupt_handler };
    assert(sigemptyset(&action.sa_mask) == 0);
    assert(sigaction(SIGUSR1, &action, NULL) == 0);
    assert(pthread_create(&thread, NULL, interrupted_receive, &context) == 0);
    int fd = wait_until_polled();
    usleep(2000);
    assert(pthread_kill(thread, SIGUSR1) == 0);
    assert(pthread_join(thread, NULL) == 0);
    gone(fd);

    int type[] = {PTHREAD_CANCEL_DEFERRED, PTHREAD_CANCEL_ASYNCHRONOUS};
    for (size_t i = 0; i < sizeof(type) / sizeof(type[0]); ++i) {
        atomic_store(&timed_queue, -1);
        atomic_store(&cancellation_type, type[i]);
        assert(pthread_create(&thread, NULL, canceled_receive, &context) == 0);
        fd = wait_until_polled();
        assert(pthread_cancel(thread) == 0);
        void *status;
        assert(pthread_join(thread, &status) == 0);
        assert(status == PTHREAD_CANCELED);
        gone(fd);
        assert(atomic_load(&outer_cleanup_calls) == (int)i + 1);
    }
    assert(close(rx) == 0 && close(tx) == 0);
    puts("absolute expiry, >INT32 wait readiness, zero-length/datagram padding ABI, horizon/unreachable readiness, genuine EMFILE and EINTR, registration failures and cancellation cleanup: pass");
}
