import Proofs.Discv5EmitDoneRISCV64Safety

namespace Discv5.EmitDone.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement stackPointer)

set_option maxRecDepth 7000
set_option Elab.async false

private theorem public_slot {s u : Machine} (sp : stackPointer s = stackPointer u) (i : Nat) :
    spillSlot s i = spillSlot u i := by
  change stackPointer s - 112#64 + BitVec.ofNat 64 (8 * i) = stackPointer u - 112#64 + BitVec.ofNat 64 (8 * i)
  rw [sp]

private theorem public_spills (s u : Machine) (base : Address) (sp : stackPointer s = stackPointer u)
    (n : Nat) (fit : n ≤ 13) : spillsTrace s base n fit = spillsTrace u base n fit := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spillsTrace, spillsTrace, ih (by omega), public_slot sp]

private theorem public_restore (s u : Machine) (base : Address) (sp : stackPointer s = stackPointer u)
    (n : Nat) (fit : n ≤ 13) : restoreTrace s base n fit = restoreTrace u base n fit := by
  induction n with
  | zero => rfl
  | succ n ih => rw [restoreTrace, restoreTrace, ih (by omega), public_slot sp]

private theorem action_public {p q : Placement} {s u : Machine} {e f : Nat} {base : Address}
    (left : Entry p e s base) (right : Entry q f u base) (pub : SamePublic p q s u) :
    Discv5.Action.RISCV64.SamePublic p q (actionStart p s base) (actionStart q u base) := by
  have a := (prepare_action left).2
  have b := (prepare_action right).2
  have fieldsA := action_memory_values left
  have fieldsB := action_memory_values right
  refine ⟨?_, (action_link a).trans (action_link b).symm, ?_,
    fieldsA.buffer.trans (pub.buffer.trans fieldsB.buffer.symm),
    fieldsA.capacity.trans (pub.capacity.trans fieldsB.capacity.symm),
    fieldsA.used.trans (pub.used.trans fieldsB.used.symm),
    (original_action_values left).1.trans (original_action_values right).1.symm⟩
  · unfold stackPointer
    rw [a.sp, b.sp]
    change ((Discv5.Bucket.RISCV64.stack s).base : Address) = (Discv5.Bucket.RISCV64.stack u).base
    simp only [Discv5.Bucket.RISCV64.stack, pub.stack]
  · unfold Discv5.Action.RISCV64.scratchField
    rw [fieldsA.scratch, fieldsB.scratch, pub.scratch]

private theorem copy_canonical_trace {layout : Discv5.Copy.RISCV64.Placement} {base : Address} {s t : Machine}
    {events : List Discv5.Copy.RISCV64.Access} (entry : Discv5.Copy.RISCV64.Entry layout base s)
    (called : Discv5.Copy.RISCV64.Call base s t events) :
    events = Discv5.Copy.RISCV64.publicTrace base (Discv5.Copy.RISCV64.output s).size
      (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s) := by
  have index {r : Region} (valid : r.Valid) {i : Nat} (fit : i < r.size) :
      r.Contains (r.base + BitVec.ofNat 64 i) := by
    have bounds : r.base.toNat + r.size ≤ 2^64 := valid
    unfold Region.Contains
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
    omega
  have countKnown : s.regs.get? .x12 = some (BitVec.ofNat 64 (Discv5.Copy.RISCV64.output s).size) := by
    rw [Discv5.Copy.RISCV64.output, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact entry.lengthRegister
  obtain ⟨replay, _, returned, _⟩ := Discv5.Copy.RISCV64.loop_fetched entry.ram
    (Discv5.Copy.RISCV64.Kept.refl s) (RAMFrame.refl _ _) entry.loaded entry.codeAligned entry.imageFit
    entry.atEntry entry.outputRegister entry.sourceRegister entry.linkRegister entry.linkAligned
    (Discv5.Copy.RISCV64.output s).size (Discv5.Copy.RISCV64.count s).isLt countKnown
    (fun _ => index entry.outputFit) (fun _ => index entry.inputFit)
  have first : ∀ event ∈ Discv5.Copy.RISCV64.publicTrace base (Discv5.Copy.RISCV64.output s).size
      (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s), event.pc ≠ Discv5.Copy.RISCV64.link s := by
    intro event seen equal
    obtain ⟨i, fits, atPC⟩ := Discv5.Copy.RISCV64.trace_pcs seen
    apply entry.returnOutside
    rw [← equal, atPC]
    exact index entry.imageFit fits
  exact (Discv5.Copy.RISCV64.retires_first_unique called.retires replay.forget called.returns
    returned called.first first).2

private theorem copy_trace {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (ready : CopyReady p s (copyStart p s t base) base)
    {events : List Discv5.Copy.RISCV64.Access}
    (called : Discv5.Copy.RISCV64.Call (copyPC base) (copyStart p s t base) u events) :
    events = Discv5.Copy.RISCV64.publicTrace (copyPC base) 32 (payloadRegion p s).base (targetPointer s) := by
  let child := copyStart p s t base
  obtain ⟨out, src, _⟩ := copy_region_arguments ready
  have exactTrace := copy_canonical_trace (copy_entry entry fits ready) called
  change events = Discv5.Copy.RISCV64.publicTrace (copyPC base) (Discv5.Copy.RISCV64.output child).size
    (Discv5.Copy.RISCV64.output child).base (Discv5.Copy.RISCV64.input child).base at exactTrace
  rw [out, src] at exactTrace
  exact exactTrace

theorem traces_agree {p q : Placement} {s u : Machine} {e f : Nat} {base : Address} {trace other : Transcript}
    (action : CheckedAction) (left : Entry p e s base) (right : Entry q f u base) (pub : SamePublic p q s u)
    (a : TraceShape p s base trace) (b : TraceShape q u base other) : trace = other := by
  have starts : trace.before = other.before := by
    rw [a.start, b.start]
    simp only [enterActionTrace, prepareTrace, public_spills s u base pub.stack 13 (by decide)]
  have ends : trace.after = other.after := by
    rw [a.finish, b.finish]
    simp only [returnTrace, public_restore s u base pub.stack 13 (by decide)]
  obtain ⟨v, acted⟩ := a.action
  obtain ⟨w, actedPeer⟩ := b.action
  have actions := action.publicTrace p q e f (actionStart p s base) (actionStart q u base) (actionPC base) v w
    trace.action other.action (action_entry left) (action_entry right) (action_public left right pub) acted actedPeer
  have upper : Fits p s ↔ Fits q u := by
    change (length ≤ Discv5.Action.RISCV64.available p s) ↔ (length ≤ Discv5.Action.RISCV64.available q u)
    unfold Discv5.Action.RISCV64.available
    rw [pub.capacity, pub.used]
  have out : outputRegion p s = outputRegion q u := by
    unfold outputRegion Discv5.Action.RISCV64.output
    rw [pub.buffer, pub.used]
  have middle : trace.payload = other.payload ∧ trace.copy = other.copy := by
    have leftTail := a.tail
    have rightTail := b.tail
    by_cases fits : Fits p s
    · have peer := upper.mp fits
      rw [if_pos fits] at leftTail
      rw [if_pos peer] at rightTail
      obtain ⟨payload, x, y, ready, copied⟩ := leftTail
      obtain ⟨payloadPeer, x', y', readyPeer, copiedPeer⟩ := rightTail
      refine ⟨?_, ?_⟩
      · rw [payload, payloadPeer]
        simp only [payloadTrace, foundAddress, out]
      · rw [copy_trace left fits ready copied, copy_trace right peer readyPeer copiedPeer]
        simp only [payloadRegion, out, pub.target]
    · have peer : ¬Fits q u := fun h => fits (upper.mpr h)
      rw [if_neg fits] at leftTail
      rw [if_neg peer] at rightTail
      exact ⟨leftTail.1.trans rightTail.1.symm, leftTail.2.trans rightTail.2.symm⟩
  cases trace
  cases other
  simp only [Transcript.mk.injEq]
  exact ⟨starts, actions, middle.1, middle.2, ends⟩

end Discv5.EmitDone.RISCV64
