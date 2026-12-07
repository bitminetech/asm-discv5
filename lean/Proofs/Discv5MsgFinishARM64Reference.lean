import Proofs.Discv5MsgFinishARM64Run
import Proofs.Discv5StoreBEARM64Contract

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (wordBytes write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_append read_written readBytes_length)
open Discv5.StoreBE.ARM64 (writeBytes_commute_patch)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem move_bytes (m : Memory) (a b : Address) (left right : List (BitVec 8))
    (apart : ∀ i < left.length, ∀ j < right.length,
      a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.writeBytes a left).writeBytes b right = (m.writeBytes b right).writeBytes a left := by
  induction left generalizing m a with
  | nil => rfl
  | cons first rest ih =>
    change ((m.write8 a first).writeBytes (a + 1#64) rest).writeBytes b right =
      ((m.writeBytes b right).write8 a first).writeBytes (a + 1#64) rest
    have head : ∀ j < right.length, a ≠ b + BitVec.ofNat 64 j := by
      intro j hj
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart 0 (by simp) j hj
    rw [ih _ _ (by
      intro i hi j hj
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact apart (1 + i) (by simp; omega) j hj)]
    rw [writeBytes_commute_patch _ _ _ _ _ head]

private theorem overwrite_byte (m : Memory) (a : Address) (old new : BitVec 8) :
    (m.write8 a old).write8 a new = m.write8 a new := by
  ext p
  by_cases same : p = a
  · subst p
    simp only [Memory.write8, Memory.rawPerm]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      obtain ⟨perm, value⟩ := cell
      cases perm <;> rfl
  · simp only [Memory.write8, if_neg same]

private theorem overwrite_bytes (m : Memory) (a : Address) (old new : List (BitVec 8))
    (same : old.length = new.length) (nonwrap : a.toNat + old.length ≤ 2^64) :
    (m.writeBytes a old).writeBytes a new = m.writeBytes a new := by
  induction old generalizing m a new with
  | nil =>
    have empty := List.length_eq_zero_iff.mp same.symm
    rw [empty]
    rfl
  | cons b tail ih =>
    cases new with
    | nil => contradiction
    | cons c rest =>
      change (((m.write8 a b).writeBytes (a + 1#64) tail).write8 a c).writeBytes (a + 1#64) rest =
        (m.write8 a c).writeBytes (a + 1#64) rest
      have disjoint (i : Nat) (hi : i < tail.length) : a ≠ a + 1#64 + BitVec.ofNat 64 i := by
        intro equal
        have fit : 1 + i < 2^64 := by simp only [List.length_cons] at nonwrap; omega
        have sum : a.toNat + (1 + i) < 2^64 := by simp only [List.length_cons] at nonwrap; omega
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at equal
        have bad := congrArg BitVec.toNat equal
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt sum] at bad
        omega
      rw [← writeBytes_commute_patch _ _ _ _ _ disjoint, overwrite_byte]
      exact ih _ _ _ (by simpa only [List.length_cons, Nat.succ.injEq] using same) (by
        simp only [List.length_cons] at nonwrap
        by_cases nowrap : a.toNat + 1 < 2^64
        · rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt nowrap]
          omega
        · have tailLen : tail.length = 0 := by omega
          rw [tailLen]
          have bound := (a + 1#64).isLt
          omega)

private theorem shiftedApart {s : State} (entry : Entry s)
    (off width off' width' : Nat) (left : off + width ≤ (output s).size)
    (right : off' + width' ≤ (output s).size) (ordered : off + width ≤ off' ∨ off' + width' ≤ off) :
    ∀ i < width, ∀ j < width',
      destination s + BitVec.ofNat 64 off + BitVec.ofNat 64 i ≠
        destination s + BitVec.ofNat 64 off' + BitVec.ofNat 64 j := by
  intro i hi j hj eq
  have h := output_nowrap entry
  change (destination s).toNat + (output s).size < 2^64 at h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have bad := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show off + i < 2^64 by omega), Nat.mod_eq_of_lt (show off' + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show (destination s).toNat + (off + i) < 2^64 by omega),
    Nat.mod_eq_of_lt (show (destination s).toNat + (off' + j) < 2^64 by omega)] at bad
  omega

theorem encoded_size (s : State) : (encoded s).length = (output s).size := by
  have n : (readPayload s).length = (length s).toNat := readBytes_length _ _ _
  unfold encoded reference body output fixedSize littleEndianWord
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, n, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  omega

private theorem wordBytes_nat (n : Nat) (fits : n < 2^64) :
    wordBytes (BitVec.ofNat 64 n) = littleEndianWord n := by
  unfold wordBytes littleEndianWord
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from by decide]
  simp only [List.map_cons, List.map_nil, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits, Nat.shiftRight_eq_div_pow]

theorem memory_serialized {s : State} (entry : Entry s) :
    outputMemory s = (spilled s).writeBytes (destination s) (encoded s) := by
  let d := destination s
  let front := wordBytes 1304 ++ wordBytes 24
  let count := wordBytes (BitVec.ofNat 64 (messageLength s))
  let tail := [(kind s).truncate 8] ++ header (length s) ++ readPayload s
  have headLen : front.length = 16 := rfl
  have countLen : count.length = 8 := rfl
  have zeroLen : (wordBytes 0).length = 8 := rfl
  have len : (readPayload s).length = (length s).toNat := readBytes_length _ _ _
  have tailLen : tail.length = messageLength s := by
    simp only [tail, messageLength, List.length_append, List.length_cons, List.length_nil, len]
  have fit : 24 + tail.length = (output s).size := by
    rw [tailLen]
    unfold messageLength output fixedSize
    simp only [Nat.add_assoc]
  have room : 24 + tail.length ≤ (output s).size := Nat.le_of_eq fit
  have pointerNat : (d + 16#64).toNat = d.toNat + 16 := by
    have bound := output_nowrap entry
    change d.toNat + (output s).size < 2^64 at bound
    rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have front_base : (d + BitVec.ofNat 64 0) = d := BitVec.add_zero _
  have swap_front : ∀ i < (wordBytes 0).length, ∀ j < front.length,
      d + 16#64 + BitVec.ofNat 64 i ≠ d + BitVec.ofNat 64 j := by
    intro i hi j hj
    have sep := shiftedApart entry 16 8 0 16 (by omega) (by omega) (.inr (by decide)) i
      (zeroLen ▸ hi) j (headLen ▸ hj)
    rwa [front_base] at sep
  have swap_tail : ∀ i < 8, ∀ j < tail.length,
      d + 16#64 + BitVec.ofNat 64 i ≠ d + 24#64 + BitVec.ofNat 64 j :=
    shiftedApart entry 16 8 24 tail.length (by omega) room (.inl (by decide))
  have frontWrite (m : Memory) :
      m.writeBytes d front = (m.writeBytes d (wordBytes 1304)).writeBytes (d + 8#64) (wordBytes 24) := by
    unfold front
    rw [writeBytes_append]
    rfl
  have next : d + 24#64 + BitVec.ofNat 64 (1 + (header (length s)).length) = payloadStart s := by
    rw [payload_offset, BitVec.add_assoc, show 24#64 = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add,
      ← Nat.add_assoc]
  have tailWrite (m : Memory) :
      m.writeBytes (d + 24#64) tail =
        ((m.write8 (typeAddress s) ((kind s).truncate 8)).writeBytes (headerAddress s)
          (header (length s))).writeBytes (payloadStart s) (readPayload s) := by
    unfold tail
    rw [writeBytes_append, writeBytes_append, List.length_append, List.length_singleton, next]
    rfl
  have expanded :
      outputMemory s = ((((spilled s).writeBytes (d + 16#64) (wordBytes 0)).writeBytes d front).writeBytes
        (d + 24#64) tail).writeBytes (d + 16#64) count := by
    rw [tailWrite, frontWrite]
    unfold outputMemory initialized
    simp only [write64_bytes]
    rfl
  rw [expanded, move_bytes _ _ _ _ _ swap_front,
    move_bytes _ _ _ _ _ (fun i hi j hj => swap_tail i (zeroLen ▸ hi) j hj)]
  have cover : (d + 16#64).toNat + (wordBytes 0).length ≤ 2^64 := by
    rw [pointerNat, zeroLen]
    have bound := output_nowrap entry
    change d.toNat + (output s).size < 2^64 at bound
    omega
  rw [overwrite_bytes _ _ _ _ (zeroLen.trans countLen.symm) cover]
  rw [move_bytes _ _ _ _ _ (fun j hj i hi => (swap_tail i (countLen ▸ hi) j hj).symm)]
  have secondAddr : d + BitVec.ofNat 64 front.length = d + 16#64 := by rw [headLen]
  rw [← secondAddr, ← writeBytes_append]
  have thirdAddr : d + BitVec.ofNat 64 (front ++ count).length = d + 24#64 := by
    rw [List.length_append, headLen, countLen]
  rw [← thirdAddr, ← writeBytes_append]
  have countBound : messageLength s < 2^64 := by
    have cap := output_capacity entry
    rw [← fit, tailLen] at cap
    omega
  have bodyEq : body (kind s) (readPayload s) = tail := by
    unfold body tail
    rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq, List.append_assoc, List.singleton_append, List.cons_append]
  have encodedEq : encoded s = front ++ count ++ tail := by
    unfold encoded reference
    rw [bodyEq]
    dsimp only
    rw [tailLen]
    change littleEndianWord 1304 ++ littleEndianWord 24 ++ littleEndianWord (messageLength s) ++ tail =
      front ++ count ++ tail
    rw [← wordBytes_nat 1304 (by decide), ← wordBytes_nat 24 (by decide),
      ← wordBytes_nat _ countBound]
    rfl
  rw [encodedEq]

theorem reference_result {s t : State} (entry : Entry s) (run : Execution s t) :
    Copy.ARM64.readBytes t.mem (destination s) (output s).size = encoded s := by
  rw [run.restored.memory, memory_serialized entry, ← encoded_size]
  exact read_written _ _ _ (by
    rw [encoded_size]
    have := output_capacity entry
    omega)

end Discv5.MsgFinish.ARM64
