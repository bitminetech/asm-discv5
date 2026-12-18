/*
 * Local replacement of ECDH in asm-crypto 6df4597fa0c3584d5eef4f89cbc647797316853d.
 * This fragment uses the pinned unit's macros, constants and local labels.
 * A rejected scalar takes the same path for both private-key bounds.
 */
FUNCTION crypto_secp256k1_ecdh
    ENTER   E_FRAME
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    lea     E_P(%rsp), %rdi
    mov     %rbx, %rsi
    call    crypto_secp256k1_lift_x
    test    %rax, %rax
    jnz     9f
    LOAD_BE %rbp
    lea     321f(%rip), %rdx
    BELOW   %rdx
    sbb     %rdx, %rdx
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    mov     $CRYPTO_INVALID_PRIVATE_KEY, %eax
    test    %rdx, %rcx
    jz      9f
    STORE_LIMBS %rsp, E_D
    lea     E_S(%rsp), %rdi
    lea     E_D(%rsp), %rsi
    lea     E_P(%rsp), %rdx
    call    crypto_secp256k1_point_mul
    lea     E_XY(%rsp), %rdi
    lea     E_S(%rsp), %rsi
    call    crypto_secp256k1_point_affine
    STORE_COMPRESSED %r12, E_XY
    mov     $CRYPTO_OK, %eax
9:  LEAVE   E_FRAME
END_FUNCTION crypto_secp256k1_ecdh
