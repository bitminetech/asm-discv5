/* Exercise caller rollback with controlled signer returns in a separate Linux
 * executable. Ordinary vectors always link the real signer without wrapping. */
#include "discv5.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static uint64_t failure;
static unsigned calls;
extern uint64_t __real_crypto_secp256k1_sign(const void *, const void *, void *);
uint64_t __wrap_crypto_secp256k1_sign(const void *key, const void *hash, void *sig) {
    ++calls;
    if (failure)
        return failure;
    return __real_crypto_secp256k1_sign(key, hash, sig);
}

static _Alignas(8) uint8_t state[DISCV5_STATE_SIZE], before[DISCV5_STATE_SIZE];
static uint64_t config[DISCV5_CFG_SIZE / 8] = {[4] = 1, [5] = 42};
static uint64_t scratch[DISCV5_SCRATCH_SIZE / 8];
static uint64_t actions[(24 + DISCV5_ACTIONS_BASE + DISCV5_ACTIONS_PER_EVENT) / 8];
static const uint64_t tick[DISCV5_TICK_SIZE / 8] = {1, 2, 3, 4, 5};
static const uint64_t endpoint[] = {72, 24, 48, 48, EV_SET_ENDPOINT, 30303, 4, 0x0100007f, 0};
static const uint64_t entry[] = {80, 24, 56, 56, EV_SET_ENTRY, 1, 'x', 0, 1, 42};

static void reject(uint64_t status) {
    uint64_t challenge[8] = {0}, ephemeral[5] = {0}, dest[4] = {0}, signature[8], old[8];
    memset(old, 0xa5, sizeof old);
    memcpy(signature, old, sizeof old);
    calls = 0;
    assert(discv5_id_sign(config, challenge, ephemeral, dest, signature) == status);
    assert(calls == 1 && !memcmp(old, signature, sizeof old));
    memset(state, 0x5a, sizeof state);
    memcpy(before, state, sizeof state);
    assert(discv5_init(config, state) == status);
    assert(!memcmp(before, state, sizeof state));
}

static void reject_change(const uint64_t *events) {
    calls = 0;
    scratch[0] = sizeof scratch;
    actions[0] = sizeof actions;
    memcpy(before, state, sizeof state);
    assert(discv5_step(state, tick, events, scratch, actions) == DISCV5_OK);
    assert(calls == 1);
    /* The tick and reseed may advance. The sequence, signed record and
     * complete entry table including unused bytes must be restored. */
    assert(!memcmp(before + 104, state + 104, 8));
    assert(!memcmp(before + 184, state + 184, 2056 - 184));
    assert(actions[1] == 24 && actions[2] == actions[3] && actions[4] == ACT_WAKEUP);
}

int main(void) {
    reject(DISCV5_INVALID_KEY); /* Real signer, zero key. */
    memset(config, 0xff, 32);
    reject(DISCV5_INVALID_KEY); /* Real signer, noncanonical key. */
    memset(config, 0, 32);
    ((uint8_t *)config)[31] = 1;
    const uint64_t errors[] = {4, DISCV5_NO_NONCE, DISCV5_UNRECOVERABLE_NONCE};
    for (size_t i = 0; i < sizeof errors / sizeof *errors; ++i) {
        failure = errors[i];
        reject(failure == 4 ? DISCV5_INVALID_KEY : failure);
        assert(calls == 2);
        failure = 0;
        assert(discv5_init(config, state) == DISCV5_OK);
        failure = errors[i];
        reject_change(endpoint);
        reject_change(entry);
    }
    puts("PASS signing failure propagation and record rollback");
    return 0;
}
