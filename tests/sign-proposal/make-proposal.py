"""Emit a scratch-only variant of the pinned secp256k1 source."""

from argparse import ArgumentParser
from pathlib import Path
from subprocess import check_output

PIN = "6df4597fa0c3584d5eef4f89cbc647797316853d"
SYMBOL = "crypto_secp256k1_sign_bounded_proposal"
BUDGET = 8
# Private placeholder. A contract revision must allocate the public code.
EXHAUSTED = 11


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"Expected one pinned source fragment: {before!r}")
    return source.replace(before, after)


def x86_64(body):
    body = replace_once(body, """    mov     $CRYPTO_INVALID_PRIVATE_KEY, %eax
    IF_ZERO 9f
    BELOW   %r15
    mov     $CRYPTO_INVALID_PRIVATE_KEY, %eax
    jae     9f
""", """    BELOW   %r15
    setb    %al
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    setne   %cl
    and     %cl, %al
    mov     $CRYPTO_INVALID_PRIVATE_KEY, %ecx
    test    %al, %al
    mov     %ecx, %eax
    jz      9f
""")
    body = replace_once(body, """    /* T = V = HMAC_K(V);""", f"""    xor     %ebx, %ebx                  /* found a valid result */
    mov     ${BUDGET}, %ebp                /* public fixed iteration count */
    SET_ZERO S_SELECTED_R
    SET_ZERO S_SELECTED_S

    /* T = V = HMAC_K(V);""")
    body = replace_once(body, """    IF_ZERO 8f
    BELOW   %r15
    jae     8f
    STORE_LIMBS %rsp, S_K
""", """    BELOW   %r15
    setb    %al
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    setne   %cl
    and     %cl, %al
    movzbl  %al, %r12d
    mov     $1, %eax
    xor     %ecx, %ecx
    test    %r12d, %r12d
    cmovz   %rax, %r8
    cmovz   %rcx, %r9
    cmovz   %rcx, %r10
    cmovz   %rcx, %r11
    STORE_LIMBS %rsp, S_K
""")
    body = replace_once(body, """    IF_ZERO 8f
    STORE_LIMBS %rsp, S_RR
""", """    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    setne   %al
    and     %al, %r12b
    STORE_LIMBS %rsp, S_RR
""")
    body = replace_once(body, """    IF_ZERO 8f
    lea     328f(%rip), %rdx""", """    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    setne   %al
    and     %al, %r12b
    lea     328f(%rip), %rdx""")
    start = body.index("    jae     2f")
    end = body.index("9:  LEAVE", start)
    body = body[:start] + f"""    setb    %cl
    mov     (%r15), %rax
    sub     %r8, %rax
    mov     8(%r15), %rdx
    sbb     %r9, %rdx
    mov     16(%r15), %rsi
    sbb     %r10, %rsi
    mov     24(%r15), %rdi
    sbb     %r11, %rdi
    test    %cl, %cl
    cmovnz  %rax, %r8
    cmovnz  %rdx, %r9
    cmovnz  %rsi, %r10
    cmovnz  %rdi, %r11

    /* Keep only the first valid result, using fixed stack addresses. */
    mov     %ebx, %eax
    xor     $1, %eax
    and     %r12d, %eax
    or      %r12d, %ebx
    test    %eax, %eax
    .irp i, 0, 8, 16, 24
    mov     S_SELECTED_R+\\i(%rsp), %rdx
    mov     S_RR+\\i(%rsp), %rcx
    cmovnz  %rcx, %rdx
    mov     %rdx, S_SELECTED_R+\\i(%rsp)
    .endr
    /* RCX is dead here. Keep every source load unconditional. */
    mov     S_SELECTED_S(%rsp), %rcx
    cmovz   %rcx, %r8
    mov     S_SELECTED_S+8(%rsp), %rcx
    cmovz   %rcx, %r9
    mov     S_SELECTED_S+16(%rsp), %rcx
    cmovz   %rcx, %r10
    mov     S_SELECTED_S+24(%rsp), %rcx
    cmovz   %rcx, %r11
    STORE_LIMBS %rsp, S_SELECTED_S

    /* Generate the next RFC rejection state unconditionally. */
    movb    $0, S_SEP(%rsp)
    HMAC_STEP 33, S_KL+24
    HMAC_STEP 32, S_V
    dec     %ebp
    jnz     1b

    mov     ${EXHAUSTED}, %eax
    test    %ebx, %ebx
    jz      9f
    LOAD_LIMBS %rsp, S_SELECTED_S
    STORE_BE %r14, 32
    LOAD_LIMBS %rsp, S_SELECTED_R
    STORE_BE %r14, 0
    mov     $CRYPTO_OK, %eax
""" + body[end:]
    return body


def arm64(body):
    nonzero = """    orr     x13, x9, x10
    orr     x14, x11, x12
    orr     x13, x13, x14
    cmp     x13, #0
    cset    x13, ne
"""
    validity = """    BELOW   x26
    cset    x24, lo
""" + nonzero + """    and     x24, x24, x13
"""
    start = body.index("    mov     x0, #CRYPTO_INVALID_PRIVATE_KEY")
    end = body.index("    add     x15, sp, #S_D", start)
    body = body[:start] + validity + """    mov     x0, #CRYPTO_INVALID_PRIVATE_KEY
    cbz     x24, 9f
""" + body[end:]
    body = replace_once(body, "    /* T = V = HMAC_K(V);", f"""    mov     x22, #0
    mov     x23, #{BUDGET}
    SET_ZERO S_SELECTED_R
    SET_ZERO S_SELECTED_S

    /* T = V = HMAC_K(V);""")
    body = replace_once(body, """    IF_ZERO 8f
    BELOW   x26
    b.hs    8f
""", validity + """    cmp     x24, #0
    mov     x13, #1
    csel    x9, x9, x13, ne
    csel    x10, x10, xzr, ne
    csel    x11, x11, xzr, ne
    csel    x12, x12, xzr, ne
""")
    body = body.replace("    IF_ZERO 8f\n", nonzero + "    and     x24, x24, x13\n")
    start = body.index("    b.hs    2f")
    end = body.index("9:  LEAVE", start)
    body = body[:start] + f"""    cset    x27, lo
    ldp     x13, x14, [x26]
    ldp     x15, x16, [x26, #16]
    subs    x13, x13, x9
    sbcs    x14, x14, x10
    sbcs    x15, x15, x11
    sbc     x16, x16, x12
    cmp     x27, #0
    csel    x9, x13, x9, ne
    csel    x10, x14, x10, ne
    csel    x11, x15, x11, ne
    csel    x12, x16, x12, ne

    /* Keep only the first valid result. */
    eor     x27, x22, #1
    and     x27, x27, x24
    orr     x22, x22, x24
    cmp     x27, #0
    add     x17, sp, #S_SELECTED_S
    ldp     x13, x14, [x17]
    ldp     x15, x16, [x17, #16]
    csel    x9, x9, x13, ne
    csel    x10, x10, x14, ne
    csel    x11, x11, x15, ne
    csel    x12, x12, x16, ne
    STORE_LIMBS x17
    add     x17, sp, #S_SELECTED_R
    add     x16, sp, #S_RR
    LOAD_LIMBS x16
    ldp     x13, x14, [x17]
    ldp     x15, x16, [x17, #16]
    csel    x9, x9, x13, ne
    csel    x10, x10, x14, ne
    csel    x11, x11, x15, ne
    csel    x12, x12, x16, ne
    STORE_LIMBS x17

    strb    wzr, [sp, #S_SEP]
    HMAC_STEP 33, (S_KL + 24)
    HMAC_STEP 32, S_V
    subs    x23, x23, #1
    b.ne    1b

    mov     x0, #{EXHAUSTED}
    cbz     x22, 9f
    add     x15, sp, #S_SELECTED_S
    LOAD_LIMBS x15
    add     x15, x21, #32
    STORE_BE x15
    add     x15, sp, #S_SELECTED_R
    LOAD_LIMBS x15
    STORE_BE x21
    mov     x0, #CRYPTO_OK
""" + body[end:]
    return body


def riscv64(body):
    nonzero = """    or      t1, a4, a5
    or      t1, t1, a6
    or      t1, t1, a7
    snez    t1, t1
"""
    validity = """    BELOW   s9
""" + nonzero + """    and     s6, t0, t1
"""
    start = body.index("    li      a0, CRYPTO_INVALID_PRIVATE_KEY")
    end = body.index("    STORE_LIMBS sp, S_D", start)
    body = body[:start] + validity + """    li      a0, CRYPTO_INVALID_PRIVATE_KEY
    beqz    s6, 9f
""" + body[end:]
    body = replace_once(body, "    /* T = V = HMAC_K(V);", f"""    li      s4, 0
    li      s5, {BUDGET}
    SET_ZERO S_SELECTED_R
    SET_ZERO S_SELECTED_S

    /* T = V = HMAC_K(V);""")
    body = replace_once(body, """    IF_ZERO 8f
    BELOW   s9
    beqz    t0, 8f
""", validity + """    neg     t0, s6
    and     a4, a4, t0
    and     a5, a5, t0
    and     a6, a6, t0
    and     a7, a7, t0
    xori    t1, s6, 1
    or      a4, a4, t1
""")
    body = body.replace("    IF_ZERO 8f\n", nonzero + "    and     s6, s6, t1\n")
    start = body.index("    beqz    t0, 2f")
    end = body.index("9:  LEAVE", start)
    body = body[:start] + rf"""    neg     t2, t0
    mv      a0, a4
    mv      a1, a5
    mv      a2, a6
    mv      a3, a7
    ld      t1, 0(s9)
    sltu    t4, t1, a4
    sub     a4, t1, a4
    NEGATE  a5, 8
    NEGATE  a6, 16
    NEGATE  a7, 24
    .irp i, 0, 1, 2, 3
    .if \i == 0
    xor     t1, a4, a0
    and     t1, t1, t2
    xor     a4, a0, t1
    .elseif \i == 1
    xor     t1, a5, a1
    and     t1, t1, t2
    xor     a5, a1, t1
    .elseif \i == 2
    xor     t1, a6, a2
    and     t1, t1, t2
    xor     a6, a2, t1
    .else
    xor     t1, a7, a3
    and     t1, t1, t2
    xor     a7, a3, t1
    .endif
    .endr
    STORE_LIMBS sp, S_S

    /* Keep only the first valid result. */
    xori    t0, s4, 1
    and     t0, t0, s6
    or      s4, s4, s6
    neg     t0, t0
    .irp i, 0, 8, 16, 24
    ld      t1, S_SELECTED_R+\i(sp)
    ld      t2, S_RR+\i(sp)
    xor     t2, t1, t2
    and     t2, t2, t0
    xor     t1, t1, t2
    sd      t1, S_SELECTED_R+\i(sp)
    ld      t1, S_SELECTED_S+\i(sp)
    ld      t2, S_S+\i(sp)
    xor     t2, t1, t2
    and     t2, t2, t0
    xor     t1, t1, t2
    sd      t1, S_SELECTED_S+\i(sp)
    .endr

    sb      zero, S_SEP(sp)
    HMAC_STEP 33, S_KL+24
    HMAC_STEP 32, S_V
    addi    s5, s5, -1
    bnez    s5, 1b

    li      a0, {EXHAUSTED}
    beqz    s4, 9f
    LOAD_LIMBS sp, S_SELECTED_S
    STORE_BE s3, 32
    LOAD_LIMBS sp, S_SELECTED_R
    STORE_BE s3, 0
    li      a0, CRYPTO_OK
""" + body[end:]
    return body


IMPLEMENTATIONS = {"x86_64": x86_64, "arm64": arm64, "riscv64": riscv64}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("isa", choices=IMPLEMENTATIONS)
    parser.add_argument("asm_crypto", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = f"asm/core/{args.isa}/secp256k1.s"
    pinned = check_output(["git", "-C", args.asm_crypto, "show", f"{PIN}:{source}"], text=True)
    preamble, tail = pinned.split("FUNCTION crypto_secp256k1_sign\n", 1)
    body, remainder = tail.split("END_FUNCTION crypto_secp256k1_sign\n", 1)
    frame = 1016 if args.isa == "x86_64" else 1008
    preamble = replace_once(preamble, f".set S_FRAME, {frame}", f""".set S_SELECTED_R, 1000
.set S_SELECTED_S, 1032
.set S_FRAME, {frame + 64}""")
    body = IMPLEMENTATIONS[args.isa](body)
    args.output.write_text(f"{preamble}FUNCTION {SYMBOL}\n{body}END_FUNCTION {SYMBOL}\n{remainder}")


if __name__ == "__main__":
    main()
