import ImportedProofs.Secp256k1Sign.PinnedScan
import Proofs.Discv5IDVerifySHA256
import Reference.HMACSHA256

namespace Discv5.Imported.Secp256k1Sign

open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open EthLib.Cryptography.Hash
open Crypto.Reference (ByteList Digest hmacInner hmacKey hmacSha256 hmacScratchRequired)

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

private theorem hash_agrees (x : ByteArray) (fits : x.size < 2 ^ 61) :
    EthLibIdentity.Cryptography.Hash.Sha256.hash x = Sha256.hash x :=
  (EthLibIdentity.Cryptography.Hash.Sha256.hash_eq_spec x fits).trans
    ((IDVerify.sha256_specs_agree x).trans (Sha256.hash_eq_spec x fits).symm)

theorem hmac_agrees (key msg : ByteArray) (short : key.size ≤ 64) (bound : msg.size ≤ 97) :
    EthLibIdentity.Cryptography.Hash.Hmac.hmac key msg = Hmac.hmac key msg := by
  have block : EthLibIdentity.Cryptography.Hash.Hmac.blockKey key = Hmac.blockKey key := by
    unfold EthLibIdentity.Cryptography.Hash.Hmac.blockKey Hmac.blockKey
    rw [if_neg (show ¬key.size > EthLibIdentity.Cryptography.Hash.Hmac.BLOCK_SIZE from Nat.not_lt.mpr short),
        if_neg (show ¬key.size > Sha256.BLOCK_SIZE_BYTES from Nat.not_lt.mpr short)]
    rfl
  unfold EthLibIdentity.Cryptography.Hash.Hmac.hmac Hmac.hmac
  rw [block]
  let inner := Hmac.xorPad (Hmac.blockKey key) Hmac.IPAD ++ msg
  let outer := Hmac.xorPad (Hmac.blockKey key) Hmac.OPAD
  change EthLibIdentity.Cryptography.Hash.Sha256.hash
    (outer ++ EthLibIdentity.Cryptography.Hash.Sha256.hash inner) =
    Sha256.hash (outer ++ Sha256.hash inner)
  have fits : inner.size < 2 ^ 61 := by
    simp only [inner, ByteArray.size_append, Hmac.xorPad_size, Hmac.blockKey_size,
      Sha256.BLOCK_SIZE_BYTES]
    omega
  rw [hash_agrees inner fits]
  apply hash_agrees
  simp only [outer, ByteArray.size_append, Hmac.xorPad_size, Hmac.blockKey_size, Sha256.hash_size]
  decide +kernel

/-- Key and message descriptors and the scratch size are those of the
    native HMAC call sites on all three targets. -/
def keyList (k : ByteArray) : ByteList := ⟨56,24,k⟩
def messageList (m : ByteArray) : ByteList := ⟨128,24,m⟩

structure Mac (k m result : ByteArray) : Prop where
  keySize : k.size = 32
  messageSize : m.size ≤ 97
  keyFits : 24 + k.size ≤ 56
  messageFits : 24 + m.size ≤ 128
  scratchFits : hmacScratchRequired (messageList m) ≤ 200
  resultSize : result.size = 32
  output : ∃ digest : Digest, EthLib.Base.packBytes digest = result ∧
    hmacSha256 (keyList k) (messageList m) 200 =
      .ok digest (hmacInner (messageList m) (hmacKey (keyList k)) 200)

abbrev mac := EthLibIdentity.Cryptography.Hash.Hmac.hmac

theorem mac_call {k m : ByteArray} (key : k.size = 32) (msg : m.size ≤ 97) :
    Mac k m (mac k m) := by
  have room : hmacScratchRequired (messageList m) ≤ 200 := by
    change 96 + m.size ≤ 200
    omega
  rw [mac,hmac_agrees _ _ (by omega) msg]
  refine ⟨key,msg,by omega,by omega,room,Hmac.hmac_size _ _,Hmac.hmac32 k m,?_,?_⟩
  · apply ByteArray.ext
    rfl
  · rw [hmacSha256,if_neg (Nat.not_lt.mpr room)]
    rfl

def Initialized (s : NonceState) : Prop := s.key.size = 32 ∧ s.value.size = 32

def update (s : NonceState) (extra : ByteArray) : NonceState :=
  let k := mac s.key (s.value ++ extra)
  ⟨k,mac k s.value⟩

theorem update_calls {s : NonceState} (ok : Initialized s)
    {extra : ByteArray} (len : extra.size ≤ 65) :
    Mac s.key (s.value ++ extra) (update s extra).key ∧
    Mac (update s extra).key s.value (update s extra).value ∧ Initialized (update s extra) := by
  obtain ⟨a,b⟩ := ok
  have first := mac_call (m := s.value ++ extra) a (by rw [ByteArray.size_append,b]; omega)
  have second := mac_call (m := s.value) first.resultSize (by omega)
  exact ⟨first,second,first.resultSize,second.resultSize⟩

theorem next_calls {s : NonceState} (ok : Initialized s) :
    let next := (nonceNext s).2
    Mac s.key s.value next.value ∧ Mac next.key (next.value ++ ⟨#[0]⟩) (nonceReject next).key ∧
    Mac (nonceReject next).key next.value (nonceReject next).value ∧ Initialized (nonceReject next) := by
  have first := mac_call (m := s.value) ok.1 (by rw [ok.2]; decide)
  exact ⟨first,update_calls (s := (nonceNext s).2) ⟨ok.1,first.resultSize⟩
    (extra := ⟨#[0]⟩) (by decide +kernel)⟩

end Discv5.Imported.Secp256k1Sign
