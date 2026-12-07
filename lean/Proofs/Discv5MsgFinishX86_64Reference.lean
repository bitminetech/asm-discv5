import Proofs.Discv5MsgFinishX86_64Restore
import Proofs.Discv5StoreBEX86_64Contract

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (writeBytes readBytes readBytes_length)
open Discv5.StoreBE.X86_64 (ReadEq)
open Discv5.Bucket.X86_64 (offset_in spillAddress spills)

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

private theorem store_writeBytes (m : Mem) (p : Address) (bytes : List (BitVec 8)) :
    Discv5.StoreBE.X86_64.writeBytes m p bytes = writeBytes m p bytes := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b tail ih => exact ih (m.write p b) (p + 1#64)

private theorem preserve_bytes {m n : Mem} (p : Address) (bytes : List (BitVec 8)) {x : Address}
    (same : m.read x = n.read x) : (writeBytes m p bytes).read x = (writeBytes n p bytes).read x := by
  induction bytes generalizing m n p with
  | nil => exact same
  | cons b tail ih =>
    apply ih
    by_cases atHead : p = x
    · subst p
      rw [Mem.read_write_same, Mem.read_write_same]
    · rw [Mem.read_write_ne _ _ _ _ (Ne.symm atHead), Mem.read_write_ne _ _ _ _ (Ne.symm atHead)]
      exact same

private theorem write_n (m : Mem) (p v : Address) (n : Nat) :
    m.writeN p v n = writeBytes m p ((List.range n).map (fun i => BitVec.ofNat 8 (v.toNat / 256 ^ i))) := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    rw [Mem.writeN, List.range_succ_eq_map, List.map_cons, writeBytes, ih, List.map_map]
    simp only [Nat.pow_zero, Nat.div_one]
    change writeBytes (m.write p (v.setWidth 8)) (p + 1) _ =
      writeBytes (m.write p (v.setWidth 8)) (p + 1) _
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]

private theorem write_word (m : Mem) (p v : Address) :
    m.writeSize .q p v = writeBytes m p (littleEndianWord v.toNat) :=
  write_n m p v 8

private theorem append_writes (m : Mem) (p : Address) (x y : List (BitVec 8)) :
    writeBytes m p (x ++ y) = writeBytes (writeBytes m p x) (p + BitVec.ofNat 64 x.length) y := by
  induction x generalizing m p with
  | nil => simp [writeBytes]
  | cons b rest ih =>
    simp only [List.cons_append, writeBytes, List.length_cons, ih, BitVec.add_assoc, Nat.add_comm rest.length 1,
      BitVec.ofNat_add]
    rfl

private theorem move_patch (m : Mem) (p a : Address) (bytes : List (BitVec 8)) (v : BitVec 8)
    (apart : ∀ i < bytes.length, a ≠ p + BitVec.ofNat 64 i) :
    ReadEq (writeBytes (m.write a v) p bytes) ((writeBytes m p bytes).write a v) := by
  have eq := Discv5.StoreBE.X86_64.writeBytes_commute m p a bytes v apart
  rwa [store_writeBytes, store_writeBytes] at eq

private theorem move_bytes (m : Mem) (p q : Address) (x y : List (BitVec 8))
    (split : ∀ i < x.length, ∀ j < y.length, p + BitVec.ofNat 64 i ≠ q + BitVec.ofNat 64 j) :
    ReadEq (writeBytes (writeBytes m p x) q y) (writeBytes (writeBytes m q y) p x) := by
  intro a
  induction x generalizing m p with
  | nil => rfl
  | cons b tail ih =>
    change (writeBytes (writeBytes (m.write p b) (p + 1) tail) q y).read a =
      (writeBytes ((writeBytes m q y).write p b) (p + 1) tail).read a
    have head : ∀ j < y.length, p ≠ q + BitVec.ofNat 64 j := by
      intro j hj
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using split 0 (by simp) j hj
    apply Eq.trans (ih (m.write p b) (p + 1) ?_)
    · exact preserve_bytes _ _ (move_patch m q p y b head a)
    · intro i hi j hj
      rw [BitVec.add_assoc, show (1 : Address) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact split (1 + i) (by simp; omega) j hj

private theorem overwrite (m : Mem) (p : Address) (x y : List (BitVec 8))
    (same : x.length = y.length) (fits : p.toNat + x.length ≤ 2^64) :
    ReadEq (writeBytes (writeBytes m p x) p y) (writeBytes m p y) := by
  intro a
  induction x generalizing m p y with
  | nil => exact rfl
  | cons b tail ih =>
    cases y with
    | nil => contradiction
    | cons c rest =>
      change (writeBytes ((writeBytes (m.write p b) (p + 1) tail).write p c) (p + 1) rest).read a =
        (writeBytes (m.write p c) (p + 1) rest).read a
      have apart (i : Nat) (hi : i < tail.length) : p ≠ p + 1#64 + BitVec.ofNat 64 i := by
        intro eq
        simp only [List.length_cons] at fits
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at eq
        have bad := congrArg BitVec.toNat eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at bad
        omega
      have outer : ((m.write p b).write p c).read a = (m.write p c).read a := by
        by_cases eq : a = p
        · subst a
          simp
        · simp only [Mem.read_write_ne _ _ _ _ eq]
      apply (preserve_bytes _ _ (move_patch (m.write p b) (p + 1) p tail c apart a).symm).trans
      refine (ih ((m.write p b).write p c) (p + 1) rest ?_ ?_).trans (preserve_bytes _ _ outer)
      · simpa only [List.length_cons, Nat.succ.injEq] using same
      · simp only [List.length_cons] at fits
        by_cases nowrap : p.toNat + 1 < 2^64
        · rw [BitVec.toNat_add, show (1 : Address).toNat = 1 from rfl, Nat.mod_eq_of_lt nowrap]
          omega
        · have empty : tail.length = 0 := by omega
          rw [empty]
          have := (p + 1#64).isLt
          omega

private theorem shiftedApart {g : Authority} {s : Cpu} (entry : Entry g s)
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

theorem encoded_size (s : Cpu) : (encoded s).length = (output s).size := by
  have n : (payload s).length = (length s).toNat := readBytes_length _ _ _
  unfold encoded reference body output fixedSize littleEndianWord
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, n,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  omega

private theorem noStackWrite {g : Authority} {s : Cpu} (entry : Entry g s) (m : Mem)
    (a : Address) (inside : (output s).Contains a) (link : Address) :
    (m.writeSize .q (spillAddress s 8) link).read a = m.read a := by
  unfold Mem.writeSize
  apply Discv5.Bucket.X86_64.writeN_outside
  intro i hi same
  exact entry.stackSeparate (output s) (by simp) _ inside (same ▸ slot_inside entry (by decide) (by decide) hi)

private theorem write_serialized {g : Authority} {s : Cpu} (entry : Entry g s)
    (a : Address) (inside : (output s).Contains a) :
    (outputMemory s).read a = (writeBytes (spills s 6) (destination s) (encoded s)).read a := by
  let d := destination s
  let front := littleEndianWord 1304 ++ littleEndianWord 24
  let zero := littleEndianWord 0
  let count := littleEndianWord (messageLength s)
  let tail := body (kind s) (payload s)
  have fLen : front.length = 16 := rfl
  have zLen : zero.length = 8 := rfl
  have cLen : count.length = 8 := rfl
  have n : (payload s).length = (length s).toNat := readBytes_length _ _ _
  have tailLen : tail.length = messageLength s := by
    unfold tail body messageLength
    simp only [List.length_append, List.length_cons, n, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    omega
  have size : 24 + tail.length = (output s).size := by
    rw [tailLen]
    unfold messageLength output fixedSize
    simp only [Nat.add_assoc]
  have countSmall : messageLength s < 2^64 := by
    have cap := output_capacity entry
    rw [← size, tailLen] at cap
    omega
  have absorb : (d + 16#64).toNat + zero.length ≤ 2^64 := by
    have bound := output_nowrap entry
    change d.toNat + (output s).size < 2^64 at bound
    rw [zLen, BitVec.toNat_add, show (16#64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have reorder1 : ∀ i < zero.length, ∀ j < front.length,
      d + 16#64 + BitVec.ofNat 64 i ≠ d + BitVec.ofNat 64 j := by
    intro i hi j hj
    have same := shiftedApart entry 16 8 0 16 (by omega) (by omega) (.inr (by decide))
      i (zLen ▸ hi) j (fLen ▸ hj)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same
  have reorder2 : ∀ i < 8, ∀ j < tail.length,
      d + 16#64 + BitVec.ofNat 64 i ≠ d + 24#64 + BitVec.ofNat 64 j :=
    shiftedApart entry 16 8 24 tail.length (by omega) (Nat.le_of_eq size) (.inl (by decide))
  have frontWrite (m : Mem) : writeBytes m d front =
      (m.writeSize .q d 1304).writeSize .q (d + 8#64) 24 := by
    unfold front
    rw [append_writes, write_word, write_word]
    rfl
  have tailWrite (m : Mem) : writeBytes m (d + 24#64) tail =
      writeBytes (writeBytes (m.writeSize .b (typeAddress s) (Value.trunc .b (kind s)))
        (headerAddress s) (header (length s))) (payloadStart s) (payload s) := by
    have head : ((kind s).truncate 8) = (Value.trunc .b (kind s)).setWidth 8 := by
      simp only [Value.trunc, Size.mask, BitVec.truncate, BitVec.setWidth_and]
      exact (BitVec.and_allOnes (x := (kind s).setWidth 8)).symm
    have nextAddress : typeAddress s + 1 = headerAddress s := by
      unfold typeAddress headerAddress
      rw [BitVec.add_assoc]
      rfl
    unfold tail body
    have inputLen : BitVec.ofNat 64 (payload s).length = length s := by
      rw [n]
      exact BitVec.ofNat_toNat 64 (length s)
    rw [inputLen]
    change writeBytes m (typeAddress s) ((kind s).truncate 8 :: (header (length s) ++ payload s)) = _
    rw [writeBytes, head, nextAddress, append_writes]
    rfl
  have unlinked :
      (outputMemory s).read a =
        ((writeBytes (writeBytes (writeBytes (spills s 6) (d + 16#64) zero) d front) (d + 24#64) tail
          |> fun m => writeBytes m (d + 16#64) count)).read a := by
    unfold outputMemory afterCopyMemory afterHeaderMemory
    rw [write_word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countSmall]
    have removeCopy := noStackWrite entry
      (writeBytes ((initialized s).writeSize .q (spillAddress s 8) (sitePC s.rip 21))
        (headerAddress s) (header (length s))) a inside (sitePC s.rip 25)
    have removeHeader := noStackWrite entry (initialized s) a inside (sitePC s.rip 21)
    apply (preserve_bytes _ _ (preserve_bytes _ _ removeCopy)).trans
    apply (preserve_bytes _ _ (preserve_bytes _ _ (preserve_bytes _ _ removeHeader))).trans
    rw [tailWrite, frontWrite]
    unfold initialized
    rw [write_word]
    rfl
  rw [unlinked]
  let m := spills s 6
  have rotateClear : ReadEq
      (writeBytes (writeBytes (writeBytes m (d + 16#64) zero) d front) (d + 24#64) tail)
      (writeBytes (writeBytes (writeBytes m d front) (d + 24#64) tail) (d + 16#64) zero) := by
    intro focus
    exact (preserve_bytes _ _ (move_bytes m _ _ _ _ reorder1 focus)).trans
      (move_bytes _ _ _ _ _ (fun i hi j hj => reorder2 i (zLen ▸ hi) j hj) focus)
  apply (preserve_bytes _ _ (rotateClear a)).trans
  apply (overwrite _ _ _ _ (zLen.trans cLen.symm) absorb a).trans
  apply (move_bytes _ _ _ _ _ (fun j hj i hi => (reorder2 i (cLen ▸ hi) j hj).symm) a).trans
  have first : d + BitVec.ofNat 64 front.length = d + 16#64 := by rw [fLen]
  have second : d + BitVec.ofNat 64 (front ++ count).length = d + 24#64 := by rw [List.length_append, fLen, cLen]
  rw [← first, ← append_writes, ← second, ← append_writes]
  unfold encoded reference
  dsimp only
  have blocks : front ++ count ++ tail = littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
        littleEndianWord tail.length ++ tail := by
    rw [tailLen]
    rfl
  rw [blocks]

theorem reference_result {g : Authority} {s t : Cpu} (entry : Entry g s) (mem : t.mem = outputMemory s) :
    readBytes t.mem (destination s) (output s).size = encoded s := by
  rw [mem]
  have normalize : readBytes (outputMemory s) (destination s) (output s).size =
      readBytes (writeBytes (spills s 6) (destination s) (encoded s)) (destination s) (output s).size := by
    apply readBytes_eq
    intro i hi
    exact write_serialized entry _ (offset_in (Nat.le_of_lt (output_nowrap entry)) hi)
  rw [normalize, ← encoded_size]
  exact read_encoded _ _ _ (by rw [encoded_size]; have := output_capacity entry; omega)

end Discv5.MsgFinish.X86_64
