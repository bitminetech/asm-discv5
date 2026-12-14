import ImportedProofs.Discv5ENRDecode.ARM64CanonicalPairScan
import ImportedProofs.Discv5ENRDecode.ARM64ContentGeometry

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Discv5.Zero.ARM64 (Within)
open Discv5.Copy.ARM64 (readBytes readBytes_length readBytes_outside read_written)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def publishedKeyBytes (m : Memory) (out : BitVec 64) : List UInt8 :=
  (readBytes m (out + 32#64) 33).map UInt8.ofBitVec

theorem keyRegion_before (out : BitVec 64) {off width : Nat}
    (after : 65 ≤ off) (fit : off + width ≤ 2 ^ 64) {a : BitVec 64} (key : Within (out + 32#64) 33 a) :
    ¬ Within (out + BitVec.ofNat 64 off) width a := by
  rintro ⟨j, hj, atLater⟩
  obtain ⟨i, hi, atKey⟩ := key
  have same := atLater.symm.trans atKey
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add] at same
  change out + BitVec.ofNat 64 (off + j) = out + (BitVec.ofNat 64 32 + BitVec.ofNat 64 i) at same
  rw [← BitVec.ofNat_add] at same
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj out).mp same)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off + j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 32 + i < 2 ^ 64 by omega)] at offsets
  omega

theorem publishedKeyBytes_write64 {m out off} (word : BitVec 64)
    (after : 65 ≤ off) (fit : off + 8 ≤ 2 ^ 64) :
    publishedKeyBytes (m.write64 (out + BitVec.ofNat 64 off) word) out = publishedKeyBytes m out := by
  rw [Discv5.Bucket.ARM64.write64_bytes]
  unfold publishedKeyBytes
  rw [readBytes_outside]
  simpa [Discv5.Bucket.ARM64.wordBytes] using
    fun a ha => keyRegion_before out after fit (a := a) ha

private theorem publishedKeyBytes_write32 {m out off} (word : BitVec 32)
    (after : 65 ≤ off) (fit : off + 4 ≤ 2 ^ 64) :
    publishedKeyBytes (m.write32 (out + BitVec.ofNat 64 off) word) out = publishedKeyBytes m out := by
  rw [Discv5.ENREndpoint.ARM64.write32_bytes]
  unfold publishedKeyBytes
  rw [readBytes_outside]
  simpa [Discv5.ENREndpoint.ARM64.word32Bytes] using
    fun a ha => keyRegion_before out after fit (a := a) ha

theorem stringField_keepsPublishedKey (s : State) (other : fieldCase s ≠ .secp) :
    publishedKeyBytes (stringFieldMemory s) (s.readReg64 .x21) =
      publishedKeyBytes s.mem (s.readReg64 .x21) := by
  cases kind : fieldCase s with
  | ignore | id | invalidId => rw [stringFieldMemory, kind]
  | secp => exact (other kind).elim
  | ipv4 =>
    simp only [stringFieldMemory, kind, ipv4FieldMemory]
    split
    · change publishedKeyBytes ((s.mem.write32 (s.readReg64 .x21 + 80#64) _).write64
        (s.readReg64 .x21 + 120#64) _) (s.readReg64 .x21) = _
      rw [publishedKeyBytes_write64 (off := 120) _ (by decide) (by decide),
        publishedKeyBytes_write32 (off := 80) _ (by decide) (by decide)]
    · rfl
  | ipv6 =>
    simp only [stringFieldMemory, kind, ipv6FieldMemory]
    split
    · rw [publishedKeyBytes_write64 (off := 120) _ (by decide) (by decide),
        publishedKeyBytes_write64 (off := 104) _ (by decide) (by decide),
        publishedKeyBytes_write64 (off := 96) _ (by decide) (by decide)]
    · rfl
  | udp4 =>
    simp only [stringFieldMemory, kind, portFieldMemory]
    split
    · rw [publishedKeyBytes_write64 (off := 120) _ (by decide) (by decide),
        publishedKeyBytes_write64 (off := PortSlot.udp4.outputOffset) _ (by decide) (by decide)]
    · rfl
  | udp6 =>
    simp only [stringFieldMemory, kind, portFieldMemory]
    split
    · rw [publishedKeyBytes_write64 (off := 120) _ (by decide) (by decide),
        publishedKeyBytes_write64 (off := PortSlot.udp6.outputOffset) _ (by decide) (by decide)]
    · rfl

theorem stringField_publishesKey (s : State) (secp : fieldCase s = .secp)
    (width : s.readReg64 .x11 = 33#64) :
    publishedKeyBytes (stringFieldMemory s) (s.readReg64 .x21) =
      (readBytes s.mem (s.readReg64 .x10) 33).map UInt8.ofBitVec := by
  rw [stringFieldMemory, secp, secpFieldMemory, if_pos width, publishedKeyBytes]
  congr 1
  exact (by
    have copy := read_written s.mem (s.readReg64 .x21 + 32#64) (readBytes s.mem (s.readReg64 .x10) 33)
      (by rw [readBytes_length]; decide)
    rwa [readBytes_length] at copy)

theorem publishedKeyBytes_congr {m n : Memory} {out : BitVec 64}
    (keep : ∀ a, Within (out + 32#64) 33 a → n.cells a = m.cells a) :
    publishedKeyBytes n out = publishedKeyBytes m out := by
  unfold publishedKeyBytes
  congr 1
  apply List.ext_getElem
  · simp only [readBytes_length]
  · intro i hi _
    have inside : i < 33 := by simpa only [readBytes_length] using hi
    simp only [copyByte _ _ _ _ inside, Memory.read8, keep _ ⟨i, inside, rfl⟩]

theorem pairSlot_keepsPublishedKey {base target encoded table out stack off wire rows s prepared}
    (loan : PairLoan base target encoded table out stack)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (present : pairValuePresent s) (setup : PairValueSetup s prepared) :
    publishedKeyBytes (pairSlotMemory base prepared) out.base = publishedKeyBytes s.mem out.base := by
  have slot : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  apply publishedKeyBytes_congr
  intro a key
  have fit : pairSlotOffset s + 24 ≤ 2^64 :=
    Nat.le_trans (pairSlotOffset_fits present) (by decide)
  have after : 65 ≤ pairSlotOffset s := by unfold pairSlotOffset; omega
  have atSlot := (pairSlotMemory_frame base prepared).1 a
    (by rw [slot]; exact keyRegion_before _ after fit key)
  rw [atSlot, setup.memory, inv.sp]
  apply writeWord_outside
  intro j hj eq
  have outHit := sliceInRegion loan.outValid (off := 32) (n := 33)
    (Nat.le_trans (by decide) loan.outFit) key
  exact loan.stackApart a ⟨j, by omega, eq⟩ outHit

end Discv5.ENRDecode.ARM64
