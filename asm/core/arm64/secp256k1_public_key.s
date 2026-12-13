/*
 * Local replacement of the public key entry in asm-crypto 6df4597fa0c3584d5eef4f89cbc647797316853d.
 * This fragment uses the macros, constants and local labels of that unit.
 * Always compute both key bounds before branching on validity.
 */
FUNCTION crypto_secp256k1_public_key
    ENTER   0, K_FRAME
    mov     x19, x0
    mov     x20, x1
    LOAD_BE x19
    mov     x0, #CRYPTO_INVALID_PRIVATE_KEY
    adr     x17, 321f
    BELOW   x17
    orr     x13, x9, x10
    orr     x14, x11, x12
    orr     x13, x13, x14
    csel    x13, x13, xzr, lo
    cbz     x13, 9f
    add     x15, sp, #K_D
    STORE_LIMBS x15
    LOAD_G  K_G
    add     x0, sp, #K_Q
    add     x1, sp, #K_D
    add     x2, sp, #K_G
    bl      crypto_secp256k1_point_mul
    add     x0, sp, #K_XY
    add     x1, sp, #K_Q
    bl      crypto_secp256k1_point_affine
    ldr     x9, [sp, #K_XY + 32]
    and     x9, x9, #1
    orr     x9, x9, #2
    strb    w9, [x20]
    add     x15, sp, #K_XY
    LOAD_LIMBS x15
    add     x15, x20, #1
    STORE_BE x15
    mov     x0, #CRYPTO_OK
9:  LEAVE   0, K_FRAME
END_FUNCTION crypto_secp256k1_public_key
