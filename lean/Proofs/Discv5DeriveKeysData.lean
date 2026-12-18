import Proofs.Discv5DeriveKeysMetadata
import Proofs.HKDFSHA256.ExpandContract

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HKDFSHA256 (ExpandBuffers ExpandData)
open AES128GHASH.RV64 (octets)

def Retains (m n : Memory) (p : Address) (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi → n.cells (p + BitVec.ofNat 64 k) = m.cells (p + BitVec.ofNat 64 k)

theorem Retains.trans {m n o : Memory} {p : Address} {lo hi : Nat}
    (first : Retains m n p lo hi) (second : Retains n o p lo hi) : Retains m o p lo hi :=
  fun k start stop => (second k start stop).trans (first k start stop)

theorem Updated.retains {b : Stage} {m n : Memory} {p : Address}
    (done : Updated b m n p) {lo hi : Nat} (bound : hi ≤ 752)
    (apart : ∀ k, lo ≤ k → k < hi → ¬ b.writes k) : Retains m n p lo hi := by
  intro k start stop
  apply done.unchanged
  rw [show p + BitVec.ofNat 64 k - p = BitVec.ofNat 64 k by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact apart k start stop

theorem Retains.header {m n : Memory} {p size count : Address} {lo hi off : Nat}
    (h : Retains m n p lo hi) (before : Header m (p + BitVec.ofNat 64 off) size count)
    (left : lo ≤ off) (right : off + 24 ≤ hi) :
    Header n (p + BitVec.ofNat 64 off) size count := by
  apply before.keep
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega) (by omega)

theorem Retains.payload {m n : Memory} {p : Address} {lo hi off count : Nat}
    (h : Retains m n p lo hi) (left : lo ≤ off) (right : off + count ≤ hi) :
    octets n (p + BitVec.ofNat 64 off) count = octets m (p + BitVec.ofNat 64 off) count := by
  apply List.ext_getElem
  · simp [octets]
  · intro k inside _
    have fit : k < count := by simpa [octets] using inside
    simp only [octets, List.getElem_map, List.getElem_range, Memory.read8, BitVec.add_assoc,
      ← BitVec.ofNat_add, h (off + k) (by omega) (by omega)]

structure ExtractData (m : Memory) (p : Address) (i : Input) (secret : ByteArray) : Prop where
  saltLayout : (salt i).WellFormed
  ikmLayout : (ikm secret).WellFormed
  saltBytes : EncodedByteList m (p + 64#64) (salt i)
  ikmBytes : EncodedByteList m p (ikm secret)
  capacity : m.read64 (p + 152#64) = 136
  keyHeader : Header m (p + 288#64) 56 32

theorem extract_data {m n : Memory} {p : Address} {i : Input} {secret : ByteArray}
    (metadata : Updated .extract m n p)
    (point : Header m p 64 33)
    (saltHeader : Header m (p + 64#64) 88 63)
    (secretLen : secret.size = 33)
    (shared : octets m (p + 24#64) 33 = secret.data.toList)
    (challenge : octets m (p + 88#64) 63 = i.challenge.toList) :
    ExtractData n p i secret := by
  have same : Retains m n p 0 152 :=
    metadata.retains (by decide) (by simp only [Stage.writes]; intros; omega)
  have saved := same.header (off := 64) saltHeader (by decide) (by decide)
  have kept : Header n p 64 33 := by
    apply point.keep
    intro k
    exact same k.val (by omega) (by omega)
  have layout := descriptors i secret secretLen
  have fields : Header n (p + 288#64) 56 32 ∧ n.read64 (p + 152#64) = 136 :=
    metadata.initialized
  refine ⟨layout.1, layout.2.1, ?_, ?_, fields.2, fields.1⟩
  · apply Header.encode (count := 63) (bytes := ⟨i.challenge.toArray⟩) saved i.challenge.size_toArray
    rw [BitVec.add_assoc]
    exact (same.payload (off := 88) (by decide) (by decide)).trans challenge
  · exact Header.encode kept secretLen ((same.payload (off := 24) (by decide) (by decide)).trans shared)

def expandRegions (p : Address) (stack : Region) : ExpandBuffers :=
  ⟨⟨p + 288#64, 56⟩, ⟨p + 344#64, 120⟩, p + 464#64, ⟨p + 472#64, 224⟩,
    ⟨p + 696#64, 56⟩, stack⟩

theorem expand_data {m n : Memory} {p : Address} {i : Input} {secret : ByteArray}
    (stack : Region) (metadata : Updated .expand m n p)
    (prkHeader : Header m (p + 288#64) 56 32)
    (infoHeader : Header m (p + 344#64) 120 90)
    (secretLen : secret.size = 33)
    (key : octets m (p + 312#64) 32 = (prk i secret).data.toList)
    (payload : octets m (p + 368#64) 90 = (info i.initiator i.recipient).data.toList) :
    ExpandData (expandRegions p stack) n (keyList i secret) (context i) 32 := by
  have same : Retains m n p 288 464 :=
    metadata.retains (by decide) (by simp only [Stage.writes]; intros; omega)
  have saved := same.header (off := 288) prkHeader (by decide) (by decide)
  have kept := same.header (off := 344) infoHeader (by decide) (by decide)
  have layout := (descriptors i secret secretLen).2.2
  have fields : Header n (p + 696#64) 56 0 ∧ n.read64 (p + 464#64) = 32 ∧
      n.read64 (p + 472#64) = 224 := metadata.initialized
  refine ⟨layout.1, layout.2.1, Nat.le_refl _, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, fields.2.1, ?_, ?_, fields.2.2, ?_, ?_, fields.1.capacity⟩
  · exact (by decide : 56 < 2 ^ 64)
  · exact (by decide : 120 < 2 ^ 64)
  · simp [keyList, prk_size]
  · simp [context, info_size]
  · apply Header.encode (count := 32) saved (prk_size i secret)
    rw [BitVec.add_assoc]
    exact (same.payload (off := 312) (by decide) (by decide)).trans key
  · apply Header.encode (count := 90) kept (info_size i.initiator i.recipient)
    rw [BitVec.add_assoc]
    exact (same.payload (off := 368) (by decide) (by decide)).trans payload
  · exact (by decide : 8 ≤ 224)
  · exact (by decide : 224 < 2 ^ 64)
  · exact (by decide : 8 ≤ 56)
  · exact (by decide : 56 < 2 ^ 64)

end Discv5.DeriveKeys
