import Proofs.Discv5LocalRecordRISCV64Safety

namespace Discv5.LocalRecord.RISCV64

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

private theorem copy_trace {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) (ready : CopyReady p s (copyStart p s base) base)
    {events : List Discv5.Copy.RISCV64.Access}
    (called : Discv5.Copy.RISCV64.Call (copyPC base) (copyStart p s base) u events) :
    events = Discv5.Copy.RISCV64.publicTrace (copyPC base) (originSize p s) (payload p s).base (bytesField s) := by
  let child := copyStart p s base
  obtain ⟨out, src, _⟩ := copy_region_arguments ready
  have exactTrace := copy_canonical_trace (copy_entry entry fits ready) called
  change events = Discv5.Copy.RISCV64.publicTrace (copyPC base) (Discv5.Copy.RISCV64.output child).size
    (Discv5.Copy.RISCV64.output child).base (Discv5.Copy.RISCV64.input child).base at exactTrace
  rw [out, src] at exactTrace
  exact exactTrace

private theorem BodyReplay.before_return {base stop : Address} {s t : Machine}
    {events : List Discv5.Bucket.RISCV64.Access} (ran : BodyReplay base stop s events t) :
    ∀ e ∈ events, e.pc ≠ stop := by
  induction ran with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | later
    · exact inside
    · exact ih _ later

theorem no_early_return {p : Placement} {s t : Machine} {base : Address} {trace : Transcript}
    (entry : Entry p s base) (done : Completed base s t trace) (shape : TraceShape p s base trace) :
    (∀ e ∈ trace.body, e.pc ≠ link s) ∧ (∀ e ∈ trace.copy, e.pc ≠ link s) := by
  constructor
  · cases done with
    | short body _ => simpa [Transcript.body] using body.before_return
    | copied before _ _ _ after _ =>
      intro e seen
      rcases List.mem_append.mp seen with early | late
      · exact before.before_return _ early
      · exact after.before_return _ late
  · intro e seen equal
    by_cases fits : Fits p s
    · rw [TraceShape, if_pos fits] at shape
      obtain ⟨_, _, ready, _, called⟩ := shape
      rw [copy_trace entry fits ready called] at seen
      obtain ⟨i, inside, insn⟩ := Discv5.Copy.RISCV64.trace_pcs seen
      have span := bounded_span entry.copyValid (off := i) (n := 1) (by change i + 1 ≤ 20; omega)
      have owned : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Contains (link s) := by
        rw [← equal, insn]
        simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using span 0 (by decide)
      exact entry.linkApart.1 (.inr owned)
    · rw [TraceShape, if_neg fits] at shape
      rw [shape.2.1] at seen
      simp at seen

theorem traces_agree {p q : Placement} {s u : Machine} {base : Address} {trace other : Transcript}
    (left : Entry p s base) (right : Entry q u base) (pub : SamePublic p q s u)
    (a : TraceShape p s base trace) (b : TraceShape q u base other) : trace = other := by
  have cap : capacityTrace p s base = capacityTrace q u base := by
    simp only [capacityTrace, prepareTrace, public_spills s u base pub.stack 13 (by decide), lengthField,
      pub.state, pub.buffer, pub.capacity]
  have finish : returnTrace s base = returnTrace u base := by
    simp only [returnTrace, public_restore s u base pub.stack 13 (by decide)]
  have room : Fits p s ↔ Fits q u := by
    change (headerSize + originSize p s ≤ bufferSize p s) ↔ (headerSize + originSize q u ≤ bufferSize q u)
    rw [pub.capacity, pub.length]
  have equal : trace.before = other.before ∧ trace.copy = other.copy ∧ trace.after = other.after := by
    by_cases fits : Fits p s
    · have peer := room.mp fits
      rw [TraceShape, if_pos fits] at a
      rw [TraceShape, if_pos peer] at b
      obtain ⟨start, tail, ready, _, called⟩ := a
      obtain ⟨peerStart, peerTail, peerReady, _, peerCalled⟩ := b
      refine ⟨?_, ?_, ?_⟩
      · rw [start, peerStart, cap]
        simp only [invokeTrace, headerTrace, pub.buffer]
      · rw [copy_trace left fits ready called, copy_trace right peer peerReady peerCalled]
        simp only [payload, bytesField, pub.length, pub.state, pub.buffer]
      · rw [tail, peerTail]
        simp only [successTail, finish]
    · have peer : ¬Fits q u := fun h => fits (room.mpr h)
      rw [TraceShape, if_neg fits] at a
      rw [TraceShape, if_neg peer] at b
      exact ⟨a.1.trans (by rw [cap, finish, b.1]), a.2.1.trans b.2.1.symm, a.2.2.trans b.2.2.symm⟩
  cases trace
  cases other
  simpa only [Transcript.mk.injEq] using equal

end Discv5.LocalRecord.RISCV64
