/*
 * asm-discv5 shell for macOS on x86-64: one UDP socket, the clock and random
 * bytes, through libSystem. AT&T syntax.
 * Requirements: docs/reference/shell.md. Layouts: include/discv5.inc.
 *
 * The functions use the System V AMD64 psABI and call libSystem with the
 * same convention. errno comes from __error().
 *
 * Every macro has a named parameter. In a macro without one, the Mach-O
 * assembler reads $0 to $9 as positional arguments.
 */
.set ISA_X86_64, 1
.include "discv5.inc"
.include "platform.inc"

/* libSystem numbers: the macOS SDK headers. */
.set OS_AF_INET, 2                  /* sys/socket.h */
.set OS_AF_INET6, 30                /* sys/socket.h */
.set OS_SOCK_DGRAM, 2               /* sys/socket.h */
.set OS_MSG_DONTWAIT, 0x80          /* sys/socket.h */
.set OS_IPPROTO_IPV6, 41            /* netinet/in.h */
.set OS_IPV6_V6ONLY, 27             /* netinet6/in6.h */
.set OS_POLLIN, 1                   /* sys/poll.h */
.set OS_CLOCK_MONOTONIC_RAW, 4          /* time.h */
.set OS_EINVAL, 22                  /* sys/errno.h */
.set OS_EAFNOSUPPORT, 47            /* sys/errno.h */
.set OS_SOCKADDR_SIZE, 128          /* sizeof(struct sockaddr_storage) */

/* Frame: rbx, rbp, r12-r15, then bytes of locals at rsp. bytes is 8 more than a multiple of 16. */
.macro SENTER bytes
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    push    %r14
    UNWIND_PUSH %r14
    push    %r15
    UNWIND_PUSH %r15
    sub     $\bytes, %rsp
    UNWIND_ALLOC \bytes
    UNWIND_END_PROLOGUE
.endm

.macro SLEAVE bytes
    UNWIND_BEGIN_EPILOGUE
    add     $\bytes, %rsp
    UNWIND_FREE \bytes
    pop     %r15
    UNWIND_POP %r15
    pop     %r14
    UNWIND_POP %r14
    pop     %r13
    UNWIND_POP %r13
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
.endm

/* Read errno through the launch-bound thunk before any further native call. */
.macro ERRNO reg
    call    .Lshell_receive_error
    mov     (%rax), \reg
.endm

/*
 * discv5_shell_sockaddr(endpoint, family, sockaddr) -> the sockaddr length,
 * or 0 when the endpoint does not fit a socket of the family (4 or 6). On a
 * family 6 socket an IPv4 endpoint becomes an IPv4-mapped IPv6 address.
 */
LOCAL_FUNCTION discv5_shell_sockaddr
    UNWIND_END_PROLOGUE
    mov     DISCV5_EP_FAMILY(%rdi), %r8
    movzwl  DISCV5_EP_PORT(%rdi), %r9d
    rol     $8, %r9w
    xor     %eax, %eax
    mov     %rax, (%rdx)
    mov     %rax, 8(%rdx)
    mov     %rax, 16(%rdx)
    mov     %rax, 24(%rdx)
    cmp     $4, %rsi
    jne     1f
    cmp     $4, %r8
    jne     8f
    movb    $16, (%rdx)
    movb    $OS_AF_INET, 1(%rdx)
    mov     %r9w, 2(%rdx)
    mov     DISCV5_EP_ADDRESS(%rdi), %ecx
    mov     %ecx, 4(%rdx)
    mov     $16, %eax
    ret
1:  cmp     $6, %rsi
    jne     8f
    movb    $28, (%rdx)
    movb    $OS_AF_INET6, 1(%rdx)
    mov     %r9w, 2(%rdx)
    cmp     $6, %r8
    jne     2f
    mov     DISCV5_EP_ADDRESS(%rdi), %rcx
    mov     %rcx, 8(%rdx)
    mov     DISCV5_EP_ADDRESS+8(%rdi), %rcx
    mov     %rcx, 16(%rdx)
    mov     $28, %eax
    ret
2:  cmp     $4, %r8
    jne     8f
    movw    $0xFFFF, 18(%rdx)
    mov     DISCV5_EP_ADDRESS(%rdi), %ecx
    mov     %ecx, 20(%rdx)
    mov     $28, %eax
    ret
8:  xor     %eax, %eax
    ret
END_FUNCTION discv5_shell_sockaddr

/*
 * discv5_shell_endpoint(sockaddr, endpoint) -> 1 when the address is IPv4 or
 * IPv6, written as an endpoint; an IPv4-mapped IPv6 address becomes IPv4.
 */
LOCAL_FUNCTION discv5_shell_endpoint
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
    mov     %rax, (%rsi)
    mov     %rax, 8(%rsi)
    mov     %rax, 16(%rsi)
    mov     %rax, 24(%rsi)
    movzwl  2(%rdi), %ecx
    rol     $8, %cx
    mov     %rcx, DISCV5_EP_PORT(%rsi)
    movzbl  1(%rdi), %ecx
    cmp     $OS_AF_INET, %ecx
    jne     1f
    mov     4(%rdi), %edx
    jmp     3f
1:  cmp     $OS_AF_INET6, %ecx
    jne     8f
    mov     8(%rdi), %rdx                   /* address bytes 0 to 9 zero, 10 and 11 all ones */
    movzwl  16(%rdi), %ecx
    or      %rcx, %rdx
    jnz     2f
    cmpw    $-1, 18(%rdi)
    jne     2f
    mov     20(%rdi), %edx                  /* IPv4-mapped */
3:  mov     %edx, DISCV5_EP_ADDRESS(%rsi)
    movq    $4, DISCV5_EP_FAMILY(%rsi)
    mov     $1, %eax
    ret
2:  mov     8(%rdi), %rdx
    mov     %rdx, DISCV5_EP_ADDRESS(%rsi)
    mov     16(%rdi), %rdx
    mov     %rdx, DISCV5_EP_ADDRESS+8(%rsi)
    movq    $6, DISCV5_EP_FAMILY(%rsi)
    mov     $1, %eax
    ret
8:  xor     %eax, %eax
    ret
END_FUNCTION discv5_shell_endpoint

/* discv5_shell_now() -> milliseconds of CLOCK_MONOTONIC_RAW, or 0 when the clock fails. */
LOCAL_FUNCTION discv5_shell_now
    sub     $8, %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     $OS_CLOCK_MONOTONIC_RAW, %edi
    call    *_clock_gettime_nsec_np@GOTPCREL(%rip)
    xor     %edx, %edx
    mov     $1000000, %ecx
    div     %rcx
    UNWIND_BEGIN_EPILOGUE
    add     $8, %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION discv5_shell_now

/*
 * discv5_shell_clock(tick) -> status: the time in milliseconds and 32 random
 * bytes from getentropy. OS_ERROR when either fails. rbx tick, rbp status.
 */
FUNCTION discv5_shell_clock
    SENTER  8
    mov     %rdi, %rbx
    mov     $DISCV5_OS_ERROR, %ebp
    call    discv5_shell_now
    test    %rax, %rax
    jz      9f
    mov     %rax, DISCV5_TICK_NOW(%rbx)
    lea     DISCV5_TICK_ENTROPY(%rbx), %rdi
    mov     $32, %esi
    call    .Lshell_clock_entropy
    test    %eax, %eax
    jnz     9f
    xor     %ebp, %ebp
9:  mov     %rbp, %rax
    SLEAVE  8
END_FUNCTION discv5_shell_clock

/*
 * discv5_shell_open(endpoint, context, event) -> status 0: a UDP socket bound
 * to the endpoint. An IPv6 socket also takes IPv4. The OPENED event holds 0
 * and the bound endpoint, or the OS error.
 * rbx endpoint, rbp context, r12 event, r13 socket, r14 error.
 * Locals: rsp the sockaddr, rsp + 128 its length, rsp + 132 an int.
 */
FUNCTION discv5_shell_open
    SENTER  152
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    movq    $DISCV5_EV_OPENED_SIZE, DISCV5_EV_SIZE(%r12)
    movq    $DISCV5_EVENT_OPENED, DISCV5_EV_KIND(%r12)
    xor     %eax, %eax
    mov     %rax, DISCV5_EV_ERROR(%r12)
    mov     %rax, DISCV5_EV_OPENED_ENDPOINT(%r12)
    mov     %rax, DISCV5_EV_OPENED_ENDPOINT+8(%r12)
    mov     %rax, DISCV5_EV_OPENED_ENDPOINT+16(%r12)
    mov     %rax, DISCV5_EV_OPENED_ENDPOINT+24(%r12)
    mov     $-1, %r13
    mov     %r13, DISCV5_SHELL_SOCKET(%rbp)
    CALL_GLOBAL __error                     /* resolve TLS before any fallible operation */
    mov     %rax, %r15
    mov     DISCV5_EP_FAMILY(%rbx), %rax
    mov     %rax, DISCV5_SHELL_FAMILY(%rbp)
    mov     $OS_EAFNOSUPPORT, %r14d
    mov     $OS_AF_INET, %edi
    cmp     $4, %rax
    je      1f
    mov     $OS_AF_INET6, %edi
    cmp     $6, %rax
    jne     8f
1:  mov     $OS_SOCK_DGRAM, %esi
    xor     %edx, %edx
    CALL_GLOBAL socket
    test    %eax, %eax
    js      7f
    movslq  %eax, %r13
    cmpq    $6, DISCV5_SHELL_FAMILY(%rbp)
    jne     2f
    movl    $0, 132(%rsp)
    mov     %r13d, %edi
    mov     $OS_IPPROTO_IPV6, %esi
    mov     $OS_IPV6_V6ONLY, %edx
    lea     132(%rsp), %rcx
    mov     $4, %r8d
    CALL_GLOBAL setsockopt
    test    %eax, %eax
    js      6f
2:  mov     %rbx, %rdi
    mov     DISCV5_SHELL_FAMILY(%rbp), %rsi
    mov     %rsp, %rdx
    call    discv5_shell_sockaddr
    mov     %eax, %edx
    mov     %r13d, %edi
    mov     %rsp, %rsi
    CALL_GLOBAL bind
    test    %eax, %eax
    js      6f
    movl    $OS_SOCKADDR_SIZE, 128(%rsp)
    mov     %r13d, %edi
    mov     %rsp, %rsi
    lea     128(%rsp), %rdx
    CALL_GLOBAL getsockname
    test    %eax, %eax
    js      6f
    mov     %rsp, %rdi
    lea     DISCV5_EV_OPENED_ENDPOINT(%r12), %rsi
    call    discv5_shell_endpoint
    mov     %r13, DISCV5_SHELL_SOCKET(%rbp)
    jmp     9f
6:  mov     (%r15), %r14d                   /* close the socket, keep the error */
    mov     %r13d, %edi
    CALL_GLOBAL close
    jmp     8f
7:  mov     (%r15), %r14d
8:  mov     %r14, DISCV5_EV_ERROR(%r12)
9:  xor     %eax, %eax
    SLEAVE  152
END_FUNCTION discv5_shell_open

/* Preserve the relative address of the verified receive thunk after
 * shortening open. Padding follows the return and its unwind range. */
    .fill   6, 1, 0x90

/* Keep first-use dyld work out of the interval between a failed system
 * call and the load of its errno. The GOT slot is bound at launch. */
.Lshell_receive_error:
    jmp     *___error@GOTPCREL(%rip)

/*
 * discv5_shell_send(context, action, event) -> status 0: sends a SEND action's
 * datagram. The SENT event holds 0, or the OS error.
 * rbx context, rbp action, r12 event, r13 error. The sockaddr at rsp.
 */
FUNCTION discv5_shell_send
    SENTER  136
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    movq    $DISCV5_EV_ERROR_SIZE, DISCV5_EV_SIZE(%r12)
    movq    $DISCV5_EVENT_SENT, DISCV5_EV_KIND(%r12)
    movq    $0, DISCV5_EV_ERROR(%r12)
    mov     $OS_EINVAL, %r13d
    cmpq    $DISCV5_ACTION_SEND, DISCV5_ACT_KIND(%rbp)
    jne     8f
    lea     DISCV5_ACT_SEND_TO(%rbp), %rdi
    mov     DISCV5_SHELL_FAMILY(%rbx), %rsi
    mov     %rsp, %rdx
    call    discv5_shell_sockaddr
    mov     $OS_EAFNOSUPPORT, %r13d
    test    %rax, %rax
    jz      8f
    mov     %eax, %r9d
    mov     DISCV5_SHELL_SOCKET(%rbx), %rdi
    lea     DISCV5_ACT_SEND_DATA(%rbp), %rsi
    mov     DISCV5_ACT_SEND_LEN(%rbp), %rdx
    xor     %ecx, %ecx
    mov     %rsp, %r8
    call    *_sendto@GOTPCREL(%rip)
    test    %rax, %rax
    jns     9f
    /* Read the send's errno through a launch-bound import. */
    call    *___error@GOTPCREL(%rip)
    mov     (%rax), %r13d
8:  mov     %r13, DISCV5_EV_ERROR(%r12)
9:  xor     %eax, %eax
    SLEAVE  136
END_FUNCTION discv5_shell_send

/*
 * discv5_shell_receive(context, until, event) -> status 0: waits until a
 * datagram arrives or the time until (milliseconds, the clock of
 * discv5_shell_clock) passes. The event is a DATAGRAM, or IDLE holding 0
 * when the time passed, else the OS error. Bytes past 1280 are cut off.
 * rbx context, rbp until, r12 event, r13 error, r14 readiness or byte count, r15 absolute timer tick.
 * Private locals hold the sockaddr or kevent records, pollfds and a pthread cleanup record.
 */
.set RECV_ADDR, 16
.set RECV_LEN, 144
.set RECV_POLLS, 152
.set RECV_QUEUE, 160
.set RECV_CANCEL, 168
.set RECV_HANDLER, 176
.set RECV_THREAD, 200
.set RECV_FDSET, 208
.set RECV_FRAME, 216
.set RECV_KQCHANGE, RECV_ADDR
.set RECV_KQRECEIPT, RECV_ADDR + 48

FUNCTION discv5_shell_receive
    SENTER  RECV_FRAME
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    call    discv5_shell_now
    mov     (%rbp), %rdx
    movabs  $18446744073709, %rcx          /* UINT64_MAX nanoseconds in milliseconds */
    cmp     %rcx, %rdx
    ja      Lrecv_unarmed
    cmp     %rax, %rdx
    jbe     Lrecv_immediate
    imul    $1000000, %rdx, %r15           /* absolute Mach continuous ticks on x86-64 */

    xor     %edi, %edi                    /* PTHREAD_CANCEL_DISABLE */
    lea     RECV_CANCEL(%rsp), %rsi
    CALL_GLOBAL pthread_setcancelstate
    CALL_GLOBAL kqueue
    test    %eax, %eax
    js      Lrecv_no_queue
    mov     %eax, RECV_QUEUE(%rsp)
    CALL_GLOBAL pthread_self
    mov     %rax, RECV_THREAD(%rsp)
    lea     Lrecv_cancel_close(%rip), %rcx
    mov     %rcx, RECV_HANDLER(%rsp)
    movq    $0, RECV_FDSET(%rsp)
    lea     RECV_QUEUE(%rsp), %rcx
    mov     %rcx, RECV_HANDLER+8(%rsp)
    mov     8(%rax), %rcx                 /* pthread_cleanup_push SDK layout */
    mov     %rcx, RECV_HANDLER+16(%rsp)
    lea     RECV_HANDLER(%rsp), %rcx
    mov     %rcx, 8(%rax)
    mov     RECV_CANCEL(%rsp), %edi
    xor     %esi, %esi
    CALL_GLOBAL pthread_setcancelstate

    movq    $1, RECV_KQCHANGE(%rsp)
    movw    $-7, RECV_KQCHANGE+8(%rsp)     /* EVFILT_TIMER */
    movw    $0x51, RECV_KQCHANGE+10(%rsp)  /* EV_ADD | EV_ONESHOT | EV_RECEIPT */
    movl    $0x188, RECV_KQCHANGE+12(%rsp) /* NOTE_ABSOLUTE | NOTE_MACHTIME | NOTE_MACH_CONTINUOUS_TIME */
    mov     %r15, RECV_KQCHANGE+16(%rsp)
    movq    $0, RECV_KQCHANGE+24(%rsp)
    movq    $0, RECV_KQCHANGE+32(%rsp)
    movq    $0, RECV_KQCHANGE+40(%rsp)
    mov     RECV_QUEUE(%rsp), %edi
    lea     RECV_KQCHANGE(%rsp), %rsi
    mov     $1, %edx
    lea     RECV_KQRECEIPT(%rsp), %rcx
    mov     $1, %r8d
    mov     $1, %r9d                     /* KEVENT_FLAG_IMMEDIATE */
    movq    $0, (%rsp)
    CALL_GLOBAL kevent64
    xor     %r14d, %r14d
    test    %eax, %eax
    js      Lrecv_timed_error
    mov     RECV_KQRECEIPT+16(%rsp), %r13
    test    %r13, %r13
    jnz     Lrecv_release
    mov     DISCV5_SHELL_SOCKET(%rbx), %eax
    mov     %eax, RECV_POLLS(%rsp)
    movl    $OS_POLLIN, RECV_POLLS+4(%rsp)
    movl    $OS_POLLIN, RECV_QUEUE+4(%rsp)
    lea     RECV_POLLS(%rsp), %rdi
    mov     $2, %esi
    mov     $-1, %edx
    CALL_GLOBAL poll
    test    %eax, %eax
    js      Lrecv_timed_error
    movzwl  RECV_POLLS+6(%rsp), %r14d
    test    %r14d, %r14d
    jnz     Lrecv_release
    cmpw    $OS_POLLIN, RECV_QUEUE+6(%rsp)
    je      Lrecv_release

    /* A failed poll association can report POLLNVAL. Fall back to a
       cancellable select that inspects the live descriptors directly. */
    xor     %edi, %edi
    xor     %esi, %esi
    CALL_GLOBAL pthread_setcancelstate
    mov     RECV_POLLS(%rsp), %r15d
    cmp     RECV_QUEUE(%rsp), %r15d
    cmovb   RECV_QUEUE(%rsp), %r15d
    mov     %r15d, %edi
    shr     $5, %edi
    inc     %edi
    mov     $4, %esi
    CALL_GLOBAL calloc
    test    %rax, %rax
    jz      Lrecv_select_alloc_error
    mov     %rax, RECV_FDSET(%rsp)
    mov     RECV_POLLS(%rsp), %ecx
    btsl    %ecx, (%rax)
    mov     RECV_QUEUE(%rsp), %ecx
    btsl    %ecx, (%rax)
    mov     RECV_CANCEL(%rsp), %edi
    xor     %esi, %esi
    CALL_GLOBAL pthread_setcancelstate
    lea     1(%r15), %edi
    mov     RECV_FDSET(%rsp), %rsi
    xor     %edx, %edx
    xor     %ecx, %ecx
    xor     %r8d, %r8d
    CALL_GLOBAL select$DARWIN_EXTSN
    test    %eax, %eax
    js      Lrecv_timed_error
    mov     RECV_FDSET(%rsp), %rax
    mov     RECV_POLLS(%rsp), %ecx
    btl     %ecx, (%rax)
    setc    %r14b
    jmp     Lrecv_release
Lrecv_select_alloc_error:
    ERRNO %r13d
    jmp     Lrecv_release_disabled
Lrecv_timed_error:
    ERRNO %r13d
Lrecv_release:
    xor     %edi, %edi
    xor     %esi, %esi
    CALL_GLOBAL pthread_setcancelstate
Lrecv_release_disabled:
    mov     RECV_THREAD(%rsp), %rax
    mov     RECV_HANDLER+16(%rsp), %rcx
    mov     %rcx, 8(%rax)                 /* pthread_cleanup_pop */
    lea     RECV_QUEUE(%rsp), %rdi
    call    Lrecv_cancel_close
Lrecv_restore_cancel:
    mov     RECV_CANCEL(%rsp), %edi
    xor     %esi, %esi
    CALL_GLOBAL pthread_setcancelstate
    test    %r14d, %r14d
    jnz     Lrecv_datagram
    jmp     8f
Lrecv_no_queue:
    xor     %r14d, %r14d
    ERRNO %r13d
    jmp     Lrecv_restore_cancel

Lrecv_unarmed:
    mov     $-1, %edx
    jmp     Lrecv_poll_socket
Lrecv_immediate:
    xor     %edx, %edx
Lrecv_poll_socket:
    mov     DISCV5_SHELL_SOCKET(%rbx), %eax
    mov     %eax, RECV_POLLS(%rsp)
    movl    $OS_POLLIN, RECV_POLLS+4(%rsp)
    lea     RECV_POLLS(%rsp), %rdi
    mov     $1, %esi
    CALL_GLOBAL poll
    xor     %r13d, %r13d
    test    %eax, %eax
    js      7f
    jz      8f
Lrecv_datagram:
    movl    $OS_SOCKADDR_SIZE, RECV_LEN(%rsp)
    mov     DISCV5_SHELL_SOCKET(%rbx), %rdi
    lea     DISCV5_EV_DG_DATA(%r12), %rsi
    mov     $DISCV5_MAX_PACKET, %edx
    mov     $OS_MSG_DONTWAIT, %ecx
    lea     RECV_ADDR(%rsp), %r8
    lea     RECV_LEN(%rsp), %r9
    CALL_GLOBAL recvfrom
    test    %rax, %rax
    js      7f
    mov     %rax, %r14
    lea     RECV_ADDR(%rsp), %rdi
    lea     DISCV5_EV_DG_FROM(%r12), %rsi
    call    discv5_shell_endpoint
    mov     $OS_EAFNOSUPPORT, %r13d
    test    %rax, %rax
    jz      8f
    mov     %r14, DISCV5_EV_DG_LEN(%r12)
    lea     DISCV5_EV_DG_DATA+7(%r14), %rax
    and     $~7, %rax
    mov     %rax, DISCV5_EV_SIZE(%r12)
    movq    $DISCV5_EVENT_DATAGRAM, DISCV5_EV_KIND(%r12)
    lea     DISCV5_EV_DG_DATA(%r12,%r14), %rdi  /* zero the bytes after the datagram */
    lea     (%r12,%rax), %rcx
    sub     %rdi, %rcx
    xor     %eax, %eax
    rep stosb
    jmp     9f
7:  ERRNO %r13d
8:  movq    $DISCV5_EV_ERROR_SIZE, DISCV5_EV_SIZE(%r12)
    movq    $DISCV5_EVENT_IDLE, DISCV5_EV_KIND(%r12)
    mov     %r13, DISCV5_EV_ERROR(%r12)
9:  xor     %eax, %eax
    SLEAVE  RECV_FRAME
Lrecv_cancel_close:
    mov     RECV_FDSET-RECV_QUEUE(%rdi), %rax
    mov     (%rdi), %edi
    test    %rax, %rax
    jz      Lrecv_cancel_close_fd
    push    %rdi
    mov     %rax, %rdi
    CALL_GLOBAL free
    pop     %rdi
Lrecv_cancel_close_fd:
    jmp     _close$NOCANCEL
END_FUNCTION discv5_shell_receive

/* discv5_shell_close(context) -> status 0: closes the socket. rbx context. */
FUNCTION discv5_shell_close
    SENTER  8
    mov     %rdi, %rbx
    mov     DISCV5_SHELL_SOCKET(%rbx), %rax
    cmp     $-1, %rax
    je      9f
    movq    $-1, DISCV5_SHELL_SOCKET(%rbx)
    mov     %eax, %edi
    CALL_GLOBAL close$NOCANCEL
9:  xor     %eax, %eax
    SLEAVE  8
END_FUNCTION discv5_shell_close

/* Eager named import for the clock entropy boundary. */
.Lshell_clock_entropy:
    jmp *_getentropy@GOTPCREL(%rip)
