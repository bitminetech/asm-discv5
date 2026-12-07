import Proofs.Discv5WakeupX86_64Completed

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged read_write_word writeN_outside)
open Discv5.Action.X86_64 (buffer capacity used buffer_valid countField output scratchField)

def expected (s : Cpu) : Option Record :=
  reference (capacity s) (used s) (pingTime s) (refreshTime s) (requests s)

def Result (s t : Cpu) : Prop :=
  match expected s with
  | none => t.regs.rax = 0 ∧ ∀ p, ¬ (stack s).Contains p → ¬ (nestedStack s).Contains p →
      t.mem.read p = s.mem.read p
  | some record =>
    t.regs.rax = output s ∧
    t.mem.readSize .q (countField s) = BitVec.ofNat 64 record.reservation.usedAfter ∧
    (∀ i < Action.actionHeader, t.mem.read (output s + BitVec.ofNat 64 i) = record.reservation.byte i) ∧
    t.mem.readSize .q (output s + 16#64) = record.wakeTime ∧
    ∀ p, ¬ (stack s).Contains p → ¬ (nestedStack s).Contains p →
      ¬ (Region.mk (countField s) 8).Contains p → ¬ (Region.mk (output s) length).Contains p →
      t.mem.read p = s.mem.read p

theorem allocation_metadata {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    buffer (actionBoundary s) = buffer s ∧ capacity (actionBoundary s) = capacity s ∧
      used (actionBoundary s) = used s := by
  let a := actionBoundary s
  have buf : buffer a = buffer s := by
    unfold buffer
    have field : scratchField a = scratchField s := rfl
    rw [field]
    apply read_word_unchanged
    intro i hi
    exact call_bytes_outside entry.frame (entry.actionScratchOutside i hi)
  have fit := Discv5.Action.X86_64.header_fit entry.action
  have minimum : 24 ≤ capacity a := by
    change Action.bufferHeader + used a ≤ capacity a at fit
    unfold Action.bufferHeader at fit
    omega
  have word (off : Nat) (fits : off + 8 ≤ capacity a) :
      a.mem.readSize .q (buffer a + BitVec.ofNat 64 off) =
      s.mem.readSize .q (buffer a + BitVec.ofNat 64 off) := by
    apply read_word_unchanged
    intro i hi
    apply call_bytes_outside entry.frame
    intro hit
    have within : (outputLoan s).Contains (buffer a + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact offset_in (buffer_valid entry.action) (by change off+i < capacity a; omega)
    exact (entry.writableApart _ (.inr (.inr hit))).2 within
  refine ⟨buf, ?_, ?_⟩
  · have raw := word 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at raw
    unfold capacity
    rw [raw, buf]
  · have raw := word 16 (by omega)
    unfold used countField
    change (a.mem.readSize .q (buffer a + BitVec.ofNat 64 16)).toNat =
      (s.mem.readSize .q (buffer s + BitVec.ofNat 64 16)).toNat
    rw [raw, buf]

private theorem equal_offsets {base : Address} {i j : Nat} (fi : i < 2^64) (fj : j < 2^64)
    (same : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have bits := congrArg (fun x : Address => x - base) same
  change base + BitVec.ofNat 64 i - base = base + BitVec.ofNat 64 j - base at bits
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_comm base, BitVec.add_sub_cancel] at bits
  have numbers := congrArg BitVec.toNat bits
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fi, Nat.mod_eq_of_lt fj] using numbers

theorem run_result {g : Grants} {extent : Nat} {s t : Cpu} {events : Transcript}
    (entry : Entry g extent s) (run : Run s t events) : Result s t := by
  let a := run.callState
  let b := run.actionResult
  have view : ActionView a (actionBoundary s) := run.atCall
  have allowed := view.entry entry.action
  have nested : Discv5.Action.X86_64.stack a = nestedStack s := view.nested
  obtain ⟨buf, cap, count⟩ := allocation_metadata entry
  have visible := view.samePublic
  have sameBuffer : buffer a = buffer s := visible.2.2.2.2.1.trans buf
  have sameCapacity : capacity a = capacity s := visible.2.2.2.2.2.1.trans cap
  have sameUsed : used a = used s := visible.2.2.2.2.2.2.1.trans count
  have sameOutput : output a = output s := by unfold output; rw [sameBuffer, sameUsed]
  have sameCount : countField a = countField s := by unfold countField; rw [sameBuffer]
  have size : Discv5.Action.X86_64.size a = length := visible.2.2.2.2.2.2.2
  have kindReg : Discv5.Action.X86_64.kind a = kind := run.kindReg
  have sameRef : Action.reference (capacity a) (used a) (Discv5.Action.X86_64.size a) (Discv5.Action.X86_64.kind a) =
      Action.reference (capacity s) (used s) length kind := by
    rw [sameCapacity, sameUsed, size, kindReg]
  have outside (p : Address) (wrapper : ¬ (stack s).Contains p) : a.mem.read p = s.mem.read p :=
    (congrArg (fun m : Mem => m.read p) view.memory).trans (call_bytes_outside entry.frame wrapper)
  have memEq : t.mem = if b.regs.rax = 0#64 then b.mem else b.mem.writeSize .q (payloadAddress b) b.regs.rbp := run.memory
  have outEq : t.regs.rax = b.regs.rax := run.outputReg
  have result : Discv5.Action.X86_64.Result a b := run.result
  unfold Result expected reference
  rw [← sameRef]
  unfold Discv5.Action.X86_64.Result at result
  by_cases fits : Discv5.Action.X86_64.size a ≤ Discv5.Action.X86_64.available a
  · have eq : Action.reference (capacity a) (used a) (Discv5.Action.X86_64.size a) (Discv5.Action.X86_64.kind a) =
        some _ := Action.reference_fits fits
    rw [eq] at result ⊢
    have valid := Discv5.Action.X86_64.output_valid allowed fits
    have geometry := Discv5.Action.X86_64.output_fit allowed fits
    have max := (buffer_valid allowed : (Discv5.Action.X86_64.loan a).Valid)
    change (buffer a).toNat + capacity a ≤ 2^64 at max
    have header := allowed.requestHeader
    have positive : 0 < Discv5.Action.X86_64.size a := by rw [size]; decide
    have offsetFit : Action.bufferHeader + used a < 2^64 := by omega
    have noWrap : (buffer a).toNat + (Action.bufferHeader + used a) < 2^64 := by omega
    have outputNat : (output a).toNat = (buffer a).toNat + (Action.bufferHeader + used a) := by
      unfold output
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFit, Nat.mod_eq_of_lt noWrap]
    have resultNonzero : b.regs.rax ≠ 0#64 := by
      rw [result.1]
      intro zero
      rw [zero] at outputNat
      change 0 = (buffer a).toNat + (Action.bufferHeader + used a) at outputNat
      unfold Action.bufferHeader at outputNat
      omega
    let payload := output a + BitVec.ofNat 64 16
    have storeAt : payloadAddress b = payload := congrArg (· + 16#64) result.1
    have finalMem : t.mem = b.mem.writeSize .q payload (expectedDeadline s) := by
      rw [memEq, if_neg resultNonzero, storeAt]
      exact congrArg (b.mem.writeSize .q payload) run.deadline
    have countAway (i : Nat) (hi : i < 8) : ∀ j < 8,
        countField a + BitVec.ofNat 64 i ≠ payload + BitVec.ofNat 64 j := by
      intro j hj same
      change buffer a + BitVec.ofNat 64 16 + BitVec.ofNat 64 i =
        buffer a + BitVec.ofNat 64 (Action.bufferHeader + used a) + BitVec.ofNat 64 16 + BitVec.ofNat 64 j at same
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at same
      have off := equal_offsets (by omega : 16+i < 2^64)
        (by change Action.bufferHeader + used a + 16 + j < 2^64; rw [size] at geometry; unfold length at geometry; omega) same
      unfold Action.bufferHeader at off
      omega
    refine ⟨outEq.trans (result.1.trans sameOutput), ?_, ?_, ?_, ?_⟩
    · rw [← sameCount, finalMem]
      refine (read_word_unchanged (countField a) ?_).trans result.2.1
      intro i hi
      unfold Mem.writeSize
      exact writeN_outside _ _ _ _ 8 (countAway i hi)
    · intro i hi
      rw [← sameOutput, finalMem]
      unfold Mem.writeSize
      rw [writeN_outside]
      · exact result.2.2.1 i (by change i < Discv5.Action.X86_64.size a; rw [size]; change i < 24; change i < 16 at hi; omega)
      · intro j hj same
        change j < 8 at hj
        unfold payload at same
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
        have eq := equal_offsets (by change i < 16 at hi; omega) (by omega) same
        change i < 16 at hi
        omega
    · rw [← sameOutput, finalMem]
      exact read_write_word _ _ _
    · intro p wrapper outsideNested countOff outputOff
      have notWritten : ¬ Discv5.Action.X86_64.ResultBytes a p := by
        unfold Discv5.Action.X86_64.ResultBytes
        rw [sameCount, sameOutput, size]
        exact fun h => h.elim countOff outputOff
      rw [finalMem]
      unfold Mem.writeSize
      rw [writeN_outside]
      · exact (result.2.2.2 p (nested ▸ outsideNested) notWritten).trans (outside p wrapper)
      · intro j hj same
        change j < 8 at hj
        apply notWritten
        apply Or.inr
        rw [same]
        unfold payload
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact offset_in valid (by change 16+j < Discv5.Action.X86_64.size a; rw [size]; change 16+j < 24; omega)
  · have eq : Action.reference (capacity a) (used a) (Discv5.Action.X86_64.size a) (Discv5.Action.X86_64.kind a) =
        none := Action.reference_short (Nat.lt_of_not_ge fits)
    rw [eq] at result ⊢
    refine ⟨outEq.trans result.1, ?_⟩
    intro p wrapper away
    rw [memEq, if_pos (show b.regs.rax = 0#64 from result.1)]
    exact (result.2 p (nested ▸ away)).trans (outside p wrapper)

end Discv5.Wakeup.X86_64
