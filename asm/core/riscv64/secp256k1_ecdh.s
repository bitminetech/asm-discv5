/*
 * Local replacement of ECDH in asm-crypto 6df4597fa0c3584d5eef4f89cbc647797316853d.
 * This fragment uses the pinned unit's macros, constants and local labels.
 * Use the public-key stack layout, with the lifted peer in the generator slot.
 * A rejected scalar takes the same path for both private-key bounds.
 */
FUNCTION crypto_secp256k1_ecdh
    ENTER   K_FRAME
    mv      s1, a1
    mv      s2, a2
    mv      a1, a0
    addi    a0, sp, K_G
    call    crypto_secp256k1_lift_x
    bnez    a0, 9f
    LOAD_BE s1
    lla     t5, 321f
    BELOW   t5
    or      t4, a4, a5
    or      t4, t4, a6
    or      t4, t4, a7
    snez    t4, t4
    and     t0, t0, t4
    li      a0, CRYPTO_INVALID_PRIVATE_KEY
    beqz    t0, 9f
    STORE_LIMBS sp, K_D
    addi    a0, sp, K_Q
    addi    a1, sp, K_D
    addi    a2, sp, K_G
    call    crypto_secp256k1_point_mul
    addi    a0, sp, K_XY
    addi    a1, sp, K_Q
    call    crypto_secp256k1_point_affine
    STORE_COMPRESSED s2, K_XY
    li      a0, CRYPTO_OK
9:  LEAVE   K_FRAME
END_FUNCTION crypto_secp256k1_ecdh
