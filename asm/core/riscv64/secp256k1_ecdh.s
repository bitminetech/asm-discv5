/*
 * Local replacement of ECDH in asm-crypto 6df4597fa0c3584d5eef4f89cbc647797316853d.
 * This fragment uses the pinned unit's macros, constants and local labels.
 * A rejected scalar takes the same path for both private-key bounds.
 */
FUNCTION crypto_secp256k1_ecdh
    ENTER   E_FRAME
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    addi    a0, sp, E_P
    mv      a1, s1
    call    crypto_secp256k1_lift_x
    bnez    a0, 9f
    LOAD_BE s2
    lla     t5, 321f
    BELOW   t5
    or      t4, a4, a5
    or      t4, t4, a6
    or      t4, t4, a7
    snez    t4, t4
    and     t0, t0, t4
    li      a0, CRYPTO_INVALID_PRIVATE_KEY
    beqz    t0, 9f
    STORE_LIMBS sp, E_D
    addi    a0, sp, E_S
    addi    a1, sp, E_D
    addi    a2, sp, E_P
    call    crypto_secp256k1_point_mul
    addi    a0, sp, E_XY
    addi    a1, sp, E_S
    call    crypto_secp256k1_point_affine
    STORE_COMPRESSED s3, E_XY
    li      a0, CRYPTO_OK
9:  LEAVE   E_FRAME
END_FUNCTION crypto_secp256k1_ecdh
