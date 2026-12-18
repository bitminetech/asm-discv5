import Reference.Discv5DeriveKeys
import Proofs.Discv5IDVerifySHA256
import Proofs.HKDFSHA256.Reference

namespace Discv5.DeriveKeys

open EthLib.Cryptography.Hash
open EthLibIdentity.Networking.Discv5 (SessionKeys NodeId deriveKeys)
open Crypto.Reference (hkdfExpandBytes hkdfExpand_ethlib hkdfExpandBytes_size)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def info (a b : NodeId) : ByteArray :=
  "discovery v5 key agreement".toUTF8 ++ ⟨a.toArray⟩ ++ ⟨b.toArray⟩

theorem info_size (a b : NodeId) : (info a b).size = 90 := by
  rw [info, ByteArray.size_append, ByteArray.size_append]
  change _ + a.toArray.size + b.toArray.size = _
  rw [a.size_toArray, b.size_toArray]
  decide +kernel

private theorem hash_agrees (x : ByteArray) (fits : x.size < 2 ^ 61) :
    EthLibIdentity.Cryptography.Hash.Sha256.hash x = Sha256.hash x :=
  (EthLibIdentity.Cryptography.Hash.Sha256.hash_eq_spec x fits).trans
    ((IDVerify.sha256_specs_agree x).trans (Sha256.hash_eq_spec x fits).symm)

/-- Both HMAC invocations have one key block and messages of at most
91 bytes. This discharges the length hypotheses for both SHA-256 calls. -/
theorem hmac_agrees (key msg : ByteArray) (short : key.size ≤ 64) (bound : msg.size ≤ 91) :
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

def prk (i : Input) (secret : ByteArray) :=
  Hkdf.extract ⟨i.challenge.toArray⟩ secret

def material (i : Input) (secret : ByteArray) :=
  hkdfExpandBytes (prk i secret) (info i.initiator i.recipient) 32

def splitKeys (data : ByteArray) : SessionKeys := ⟨data.extract 0 16, data.extract 16 32⟩

theorem prk_size (i : Input) (secret : ByteArray) : (prk i secret).size = 32 :=
  Hmac.hmac_size _ _

theorem material_size (i : Input) (secret : ByteArray) : (material i secret).size = 32 :=
  hkdfExpandBytes_size ..

private theorem expand_agrees (key context : ByteArray)
    (len : key.size = 32) (ctx : context.size = 90) :
    EthLibIdentity.Cryptography.Hash.Hkdf.expand key context 32 =
      .ok (hkdfExpandBytes key context 32) := by
  have agreed := hmac_agrees key (ByteArray.empty ++ context ++ ⟨#[UInt8.ofNat 1]⟩)
    (by omega) (by rw [ByteArray.size_append, ByteArray.size_append, ctx]; decide +kernel)
  have out := hkdfExpand_ethlib key context 32 (by omega) (by decide +kernel)
  unfold Hkdf.expand at out
  unfold EthLibIdentity.Cryptography.Hash.Hkdf.expand
  simp only [Hkdf.HASH_LEN, Sha256.DIGEST_SIZE_BYTES,
    EthLibIdentity.Cryptography.Hash.Hkdf.HASH_LEN, len, Nat.lt_irrefl, if_false,
    show ¬255 * 32 < (32 : Nat) by decide, show (32 + 32 - 1) / 32 = (1 : Nat) by decide,
    Hkdf.expandBlocks, EthLibIdentity.Cryptography.Hash.Hkdf.expandBlocks] at out ⊢
  rw [agreed, Except.ok.inj out]

theorem derive_agrees (i : Input) (secret : ByteArray) (size : secret.size = 33) :
    deriveKeys secret ⟨i.challenge.toArray⟩ i.initiator i.recipient =
      .ok (splitKeys (material i secret)) := by
  have extract : EthLibIdentity.Cryptography.Hash.Hkdf.extract ⟨i.challenge.toArray⟩ secret =
      prk i secret :=
    hmac_agrees _ _ (by simp [ByteArray.size]) (by omega)
  unfold deriveKeys EthLibIdentity.Cryptography.Hash.Hkdf.hkdf
  dsimp only
  rw [extract]
  have expand := expand_agrees _ _ (prk_size i secret) (info_size i.initiator i.recipient)
  unfold info at expand
  unfold EthLibIdentity.Networking.Discv5.asciiBytes
  rw [expand]
  rfl

theorem encode_split (bytes : ByteArray) (size : bytes.size = 32) :
    encode (splitKeys bytes) = bytes := by
  change bytes.extract 0 16 ++ bytes.extract 16 32 = bytes
  rw [ByteArray.extract_append_extract]
  change bytes.extract 0 32 = bytes
  rw [← size, ByteArray.extract_zero_size]

end Discv5.DeriveKeys
