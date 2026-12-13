/*
 * Local replacement of ECDH in asm-crypto 6df4597fa0c3584d5eef4f89cbc647797316853d.
 * This fragment uses the pinned unit's macros, constants and local labels.
 * A rejected scalar takes the same path for both private-key bounds.
 */
FUNCTION crypto_secp256k1_ecdh
    ENTER   0, E_FRAME
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    add     x0, sp, #E_P
    mov     x1, x19
    bl      crypto_secp256k1_lift_x
    cbnz    x0, 9f
    LOAD_BE x20
    mov     x0, #CRYPTO_INVALID_PRIVATE_KEY
    adr     x17, 321f
    BELOW   x17
    orr     x13, x9, x10
    orr     x14, x11, x12
    orr     x13, x13, x14
    csel    x13, x13, xzr, lo
    cbz     x13, 9f
    add     x15, sp, #E_D
    STORE_LIMBS x15
    add     x0, sp, #E_S
    add     x1, sp, #E_D
    add     x2, sp, #E_P
    bl      crypto_secp256k1_point_mul
    add     x0, sp, #E_XY
    add     x1, sp, #E_S
    bl      crypto_secp256k1_point_affine
    ldr     x9, [sp, #E_XY + 32]
    and     x9, x9, #1
    orr     x9, x9, #2
    strb    w9, [x21]
    add     x15, sp, #E_XY
    LOAD_LIMBS x15
    add     x15, x21, #1
    STORE_BE x15
    mov     x0, #CRYPTO_OK
9:  LEAVE   0, E_FRAME
END_FUNCTION crypto_secp256k1_ecdh
