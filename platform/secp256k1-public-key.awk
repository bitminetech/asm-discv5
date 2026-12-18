# Assemble the local callable fragments in the pinned secp256k1 unit, retaining
# the original symbol order, calling conventions and constant relocations.
$0 == "FUNCTION crypto_secp256k1_public_key" {
    ++starts
    replacing = 1
    print ".include \"secp256k1_public_key.s\""
    next
}
$0 == "END_FUNCTION crypto_secp256k1_public_key" {
    ++ends
    if (!replacing)
        exit 1
    replacing = 0
    next
}
$0 == "FUNCTION crypto_secp256k1_ecdh" {
    if (replacing)
        exit 1
    ++ecdhStarts
    replacing = 1
    print ".include \"secp256k1_ecdh.s\""
    next
}
$0 == "END_FUNCTION crypto_secp256k1_ecdh" {
    ++ecdhEnds
    if (!replacing)
        exit 1
    replacing = 0
    next
}
!replacing { print }
END {
    if (ecdhStarts != 1 || ecdhEnds != 1) {
        print "unexpected ECDH function boundaries in pinned secp256k1 unit" > "/dev/stderr"
        exit 1
    }
    if (starts != 1 || ends != 1 || replacing) {
        print "unexpected public-key function boundaries in pinned secp256k1 unit" > "/dev/stderr"
        exit 1
    }
}
