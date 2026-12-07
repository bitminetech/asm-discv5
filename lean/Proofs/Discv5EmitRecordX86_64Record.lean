import Proofs.Discv5EmitRecordX86_64Copy

namespace Discv5.EmitRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress writeN_outside read_write_word read_word_unchanged)
open Discv5.Action.X86_64 (group_span)
open Discv5.Copy.X86_64 (readBytes readBytes_length)

set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

private theorem read_index (m : Mem) (base : Address) (n i : Nat) (fits : i < n) :
    (readBytes m base n)[i]'(by rwa [readBytes_length]) = m.read (base + BitVec.ofNat 64 i) := by
  induction n generalizing base i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      change (readBytes m (base + 1#64) n)[i]'(by rw [readBytes_length]; omega) = m.read (base + BitVec.ofNat 64 (i + 1))
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        Nat.add_comm 1 i]

theorem count_offset {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (fits : Fits s) :
    (usedWord s).base.toNat + 8 ≤ (actionBytes s).base.toNat := by
  have cap := loan_valid entry
  change (Discv5.Action.X86_64.buffer s).toNat + Discv5.Action.X86_64.capacity s ≤ 2^64 at cap
  have bound := entry.usedFits
  rw [← entry.capacityHeader] at bound
  have room : Action.bufferHeader + Discv5.Action.X86_64.used s + (length (cachedLength s)) ≤ Discv5.Action.X86_64.capacity s := by
    unfold Fits at fits
    omega
  have pos : 0 < (length (cachedLength s)) := by have h := (record_length_bounds (cachedLength s)).1; omega
  have small : Action.bufferHeader + Discv5.Action.X86_64.used s < 2^64 := by omega
  have before : (Discv5.Action.X86_64.buffer s).toNat + (Action.bufferHeader + Discv5.Action.X86_64.used s) < 2^64 :=
    by omega
  unfold Action.bufferHeader at bound
  change (Discv5.Action.X86_64.buffer s + 16#64).toNat + 8 ≤
    (Discv5.Action.X86_64.buffer s + BitVec.ofNat 64 (Action.bufferHeader + Discv5.Action.X86_64.used s)).toNat
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt before]
  change ((Discv5.Action.X86_64.buffer s).toNat + 16) % 2^64 + 8 ≤ _
  rw [Nat.mod_eq_of_lt (by omega)]
  unfold Action.bufferHeader
  omega

theorem record {g : Grants} {actual : Nat} {s v w : Cpu} {encoded : ByteArray} (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base) (cnt : v.regs.rbp = s.mem.readSize .q (lengthField s)) (src : v.regs.rbx = stateAddress s)
    (size : encoded.size = cachedLength s) (cache : ∀ j < encoded.size, s.mem.read ((input s).base + BitVec.ofNat 64 j) = encoded[j]!.toBitVec)
    (used : v.mem.readSize .q (usedWord s).base = BitVec.ofNat 64 (Discv5.Action.X86_64.used s + (length (cachedLength s))))
    (header : ∀ i < (length (cachedLength s)), v.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) =
      (⟨Action.bufferHeader + Discv5.Action.X86_64.used s, (length (cachedLength s)), Discv5.Action.X86_64.used s + (length (cachedLength s)), kind⟩ :
        Action.Reservation).byte i)
    (boundary : AuthorityFrame s (copyEntryState s v).mem)
    (copied : readBytes w.mem (copyEntryState s v).regs.rdi (cachedLength s) =
      readBytes (copyEntryState s v).mem (copyEntryState s v).regs.rsi (cachedLength s))
    (frame : ∀ a, ¬(Discv5.Copy.X86_64.destination (copyEntryState s v)).Contains a →
      w.mem.read a = (copyEntryState s v).mem.read a) :
    Published s ⟨⟨Action.bufferHeader + Discv5.Action.X86_64.used s, (length (cachedLength s)), Discv5.Action.X86_64.used s + (length (cachedLength s)), kind⟩,
      encoded⟩ w := by
  have minimum := (record_length_bounds (cachedLength s)).1
  have maximum := (record_length_bounds (cachedLength s)).2.1
  have bound : cachedLength s ≤ 300 := entry.lengthLimit
  let dst := (actionBytes s).base
  have finalMem : (copyEntryState s v).mem =
      (v.mem.writeSize .q (dst + 16#64) (s.mem.readSize .q (lengthField s))).writeSize .q (spillAddress s 8) (copyResume s.rip) := by
    change ((lengthStore s v).mem).writeSize .q (spillAddress s 8) (copyResume s.rip) = _
    rw [stored_memory out, cnt]
  have dstNat (off : Nat) (hi : off < length (cachedLength s)) : (dst + BitVec.ofNat 64 off).toNat = dst.toNat + off := by
    have valid := action_valid entry fits
    change dst.toNat + length (cachedLength s) ≤ 2^64 at valid
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
      Nat.mod_eq_of_lt (show dst.toNat + off < 2^64 by omega)]
  have skipCopy (a : Address) (h : a.toNat < dst.toNat + 24 ∨ dst.toNat + 24 + cachedLength s ≤ a.toNat) :
      ¬(Discv5.Copy.X86_64.destination (copyEntryState s v)).Contains a := by
    intro hit
    unfold Discv5.Copy.X86_64.destination at hit
    change ((copyEntryState s v).regs.rdi).toNat ≤ a.toNat ∧
      a.toNat < ((copyEntryState s v).regs.rdi).toNat + v.regs.rbp.toNat at hit
    rw [copy_dest out, cnt] at hit
    change (dst + BitVec.ofNat 64 24).toNat ≤ a.toNat ∧
      a.toNat < (dst + BitVec.ofNat 64 24).toNat + cachedLength s at hit
    rw [dstNat 24 (by omega)] at hit
    omega
  have skipCall (a : Address) (notStack : ¬(stack s).Contains a) :
      (copyEntryState s v).mem.read a = (v.mem.writeSize .q (dst + 16#64) (s.mem.readSize .q (lengthField s))).read a := by
    rw [finalMem]
    apply writeN_outside
    intro i hi same
    exact notStack (same ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i hi)
  have skipLength (a : Address) (outside : a.toNat < dst.toNat + 16 ∨ dst.toNat + 24 ≤ a.toNat) :
      (v.mem.writeSize .q (dst + 16#64) (s.mem.readSize .q (lengthField s))).read a = v.mem.read a := by
    apply writeN_outside
    intro i hi eq
    have value : ((dst + 16#64) + BitVec.ofNat 64 i).toNat = dst.toNat + (16 + i) := by
      rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, dstNat]
      change i < 8 at hi
      omega
    change i < 8 at hi
    rw [← eq] at value
    rw [value] at outside
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← used]
    apply read_word_unchanged
    intro i hi
    let a := (usedWord s).base + BitVec.ofNat 64 i
    have before : (usedWord s).base.toNat + 8 ≤ dst.toNat := count_offset entry fits
    have small : a.toNat < dst.toNat := by
      have q := (usedWord s).base.isLt
      have nat := dst.isLt
      unfold a
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (show (usedWord s).base.toNat + i < 2^64 by omega)]
      omega
    have inLoan := count_in_loan entry a (by
      have extent : (usedWord s).Valid := by change (usedWord s).base.toNat + 8 ≤ 2^64; have := dst.isLt; omega
      exact offset_in extent hi)
    exact (frame a (skipCopy a (.inl (by omega)))).trans
      ((skipCall a ((entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a inLoan)).trans
        (skipLength a (.inl (by omega))))
  · intro i hi
    change i < 16 at hi
    let a := dst + BitVec.ofNat 64 i
    have below : a.toNat < dst.toNat + 16 := by unfold a; rw [dstNat i (by omega)]; omega
    have inLoan := action_in_loan entry fits a (offset_in (action_valid entry fits) (by change i < length (cachedLength s); omega))
    exact (frame a (skipCopy a (.inl (by omega)))).trans
      ((skipCall a ((entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a inLoan)).trans
        ((skipLength a (.inl (by omega))).trans (header i (by change i < length (cachedLength s); omega))))
  · have value : s.mem.readSize .q (lengthField s) = BitVec.ofNat 64 encoded.size := by
      rw [size]
      unfold cachedLength
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change w.mem.readSize .q (dst + 16#64) = _
    rw [← value, ← read_write_word v.mem (dst + 16#64) (s.mem.readSize .q (lengthField s))]
    apply read_word_unchanged
    intro i hi
    let a := dst + 16#64 + BitVec.ofNat 64 i
    have addr : a = dst + BitVec.ofNat 64 (16+i) := by
      unfold a
      rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    have above : a.toNat < dst.toNat + 24 := by rw [addr, dstNat _ (by omega)]; omega
    have inLoan := action_in_loan entry fits a (addr ▸ offset_in (action_valid entry fits) (by change 16+i < length (cachedLength s); omega))
    exact (frame a (skipCopy a (.inl above))).trans
      (skipCall a ((entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a inLoan))

  · intro i hi
    have source : (copyEntryState s v).regs.rsi = (input s).base := by change v.regs.rbx + 192#64 = _; rw [src]; rfl
    have fit : i < cachedLength s := size ▸ hi
    have bytes := copied
    rw [copy_dest out, source] at bytes
    have eq := congrArg (fun l : List (BitVec 8) => l[i]?) bytes
    dsimp only at eq
    rw [List.getElem?_eq_getElem (by rwa [readBytes_length]), List.getElem?_eq_getElem (by rwa [readBytes_length])] at eq
    have byte := Option.some.inj eq
    rw [read_index _ _ _ _ fit, read_index _ _ _ _ fit] at byte
    rw [show BitVec.ofNat 64 (dataOffset+i) = 24#64 + BitVec.ofNat 64 i from BitVec.ofNat_add 24 i, ← BitVec.add_assoc]
    exact byte.trans ((read_out_of_loan entry boundary (input s) (by simp [readRegions]) _
      (offset_in (entry.readValid _ (by simp)) fit)).trans (cache i hi))
  · intro i lower fit
    rw [size] at lower fit
    change 24 + cachedLength s ≤ i at lower
    let a := dst + BitVec.ofNat 64 i
    have upper : dst.toNat + 24 + cachedLength s ≤ a.toNat := by unfold a; rw [dstNat i fit]; omega
    have inLoan := action_in_loan entry fits a (offset_in (action_valid entry fits) fit)
    have tail := header i fit
    unfold Action.Reservation.byte at tail
    rw [if_neg (by omega : ¬i < 8), if_neg (by unfold Action.actionHeader; omega)] at tail
    exact (frame a (skipCopy a (.inr upper))).trans
      ((skipCall a ((entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a inLoan)).trans
        ((skipLength a (.inr (by omega))).trans tail))

end Discv5.EmitRecord.X86_64
