/*
 * Local replacement of the public key entry in asm-crypto 6df4597fa0c3584d5eef4f89cbc647797316853d.
 * This fragment uses the macros, constants and local labels of that unit.
 * Always compute both key bounds before branching on validity.
 */
FUNCTION crypto_secp256k1_public_key
    ENTER   K_FRAME
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    LOAD_BE %rbx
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
    STORE_LIMBS %rsp, K_D
    LOAD_G  K_G
    lea     K_Q(%rsp), %rdi
    lea     K_D(%rsp), %rsi
    lea     K_G(%rsp), %rdx
    call    crypto_secp256k1_point_mul
    lea     K_XY(%rsp), %rdi
    lea     K_Q(%rsp), %rsi
    call    crypto_secp256k1_point_affine
    STORE_COMPRESSED %rbp, K_XY
    mov     $CRYPTO_OK, %eax
9:  LEAVE   K_FRAME
END_FUNCTION crypto_secp256k1_public_key
