import Proofs.Discv5SendPacketRISCV64Safety

namespace Discv5.SendPacket.RISCV64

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
    (original_action_values left).1.trans ((congrArg length pub.length).trans (original_action_values right).1.symm)⟩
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

private theorem copy_trace {p : Placement} {s c t : Machine} {actual : Nat} {base resume : Address}
    {source output : Region} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p actual s base) (fits : Fits p s) (ready : CopyReady p s c base source output resume)
    (loans : CopyLoans p s base source output resume)
    (called : Discv5.Copy.RISCV64.Call (copyPC base) c t events) :
    events = Discv5.Copy.RISCV64.publicTrace (copyPC base) output.size output.base source.base := by
  obtain ⟨out, src, _⟩ := copy_region_arguments ready loans
  have exactTrace := copy_canonical_trace (copy_entry entry fits ready loans) called
  change events = Discv5.Copy.RISCV64.publicTrace (copyPC base) (Discv5.Copy.RISCV64.output c).size
    (Discv5.Copy.RISCV64.output c).base (Discv5.Copy.RISCV64.input c).base at exactTrace
  rwa [out, src] at exactTrace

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

private theorem body_before_return {base : Address} {s t : Machine} {trace : Transcript}
    (done : Completed base s t trace) : ∀ e ∈ trace.body, e.pc ≠ link s := by
  intro e seen
  cases done with
  | dropped before _ _ _ _ branch _ _ after _ =>
    simp only [Transcript.body, List.mem_append, List.not_mem_nil, or_false] at seen
    rcases seen with (one | two) | three
    · exact before.before_return e one
    · exact branch.before_return e two
    · exact after.before_return e three
  | emitted before _ _ _ _ middle _ _ _ batch _ _ _ after _ =>
    simp only [Transcript.body, List.mem_append] at seen
    rcases seen with ((one | two) | three) | four
    · exact before.before_return e one
    · exact middle.before_return e two
    · exact batch.before_return e three
    · exact after.before_return e four

theorem no_early_return {p : Placement} {s t : Machine} {actual : Nat} {base : Address} {trace : Transcript}
    (action : CheckedAction) (entry : Entry p actual s base) (done : Completed base s t trace)
    (shape : TraceShape p s base trace) :
    (∀ e ∈ trace.body, e.pc ≠ link s) ∧
    (∀ e ∈ trace.action.body, e.pc ≠ link s) ∧
    (∀ e ∈ trace.action.child, e.pc ≠ link s) ∧
    (∀ e ∈ trace.copy, e.pc ≠ link s) := by
  obtain ⟨v, called⟩ := shape.action
  have actionSafety := action.memorySafety p actual _ (actionPC base) v trace.action (action_entry entry) called
  refine ⟨body_before_return done, ?_, ?_, ?_⟩
  · intro e seen equal
    exact entry.linkApart.1 (.inr (.inl (.inl (equal ▸ (actionSafety.1 e seen).1))))
  · intro e seen equal
    exact entry.linkApart.1 (.inr (.inl (.inr (equal ▸ (actionSafety.2.1 e seen).1))))
  · intro e seen equal
    have phase := shape.tail
    by_cases fits : Fits p s
    · rw [if_pos fits] at phase
      obtain ⟨_, _, c, w, d, x, first, copied, second, sent⟩ := phase
      have traceA := copy_trace entry fits first (endpoint_loans entry fits) copied
      have traceB := copy_trace entry fits second (data_loans entry fits) sent
      rw [Transcript.copy, traceA, traceB, List.mem_append] at seen
      have atSite : ∃ i < 20, e.pc = copyPC base + BitVec.ofNat 64 i :=
        seen.elim Discv5.Copy.RISCV64.trace_pcs Discv5.Copy.RISCV64.trace_pcs
      obtain ⟨i, inside, insn⟩ := atSite
      have span := Discv5.Action.RISCV64.region_span entry.copyValid (off := i) (n := 1)
        (by change i + 1 ≤ 20; omega)
      have owned : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Contains (link s) := by
        rw [← equal, insn]
        simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using span 0 (by decide)
      exact entry.linkApart.1 (.inr (.inr owned))
    · rw [if_neg fits] at phase
      simp [Transcript.copy, phase.2.2.1, phase.2.2.2] at seen

theorem traces_agree {p q : Placement} {s u : Machine} {e f : Nat} {base : Address} {trace other : Transcript}
    (action : CheckedAction) (left : Entry p e s base) (right : Entry q f u base) (pub : SamePublic p q s u)
    (a : TraceShape p s base trace) (b : TraceShape q u base other) : trace = other := by
  have starts : trace.before = other.before := by
    rw [a.start, b.start]
    simp only [enterActionTrace, prepareTrace, public_spills s u base pub.stack 13 (by decide),
      lengthField, byteList, pub.scratch]
  have ends : trace.after = other.after := by
    rw [a.finish, b.finish]
    simp only [returnTrace, public_restore s u base pub.stack 13 (by decide)]
  obtain ⟨v, acted⟩ := a.action
  obtain ⟨w, actedPeer⟩ := b.action
  have actions := action.publicTrace p q e f (actionStart p s base) (actionStart q u base) (actionPC base) v w
    trace.action other.action (action_entry left) (action_entry right) (action_public left right pub) acted actedPeer
  have upper : Fits p s ↔ Fits q u := by
    change (length (packetLength p s) ≤ Discv5.Action.RISCV64.available p s) ↔
      (length (packetLength q u) ≤ Discv5.Action.RISCV64.available q u)
    unfold Discv5.Action.RISCV64.available
    rw [pub.capacity, pub.used, pub.length]
  have out : outputRegion p s = outputRegion q u := by
    unfold outputRegion Discv5.Action.RISCV64.output
    rw [pub.buffer, pub.used, pub.length]
  have middle : trace.identifier = other.identifier ∧ trace.copyId = other.copyId ∧
      trace.record = other.record ∧ trace.copyRecord = other.copyRecord := by
    have leftTail := a.tail
    have rightTail := b.tail
    by_cases fits : Fits p s
    · have peer := upper.mp fits
      rw [if_pos fits] at leftTail
      rw [if_pos peer] at rightTail
      obtain ⟨beforeE, beforeP, _, _, _, _, first, copied, second, sent⟩ := leftTail
      obtain ⟨beforeE', beforeP', _, _, _, _, first', copied', second', sent'⟩ := rightTail
      refine ⟨beforeE.trans beforeE'.symm, ?_, ?_, ?_⟩
      · rw [copy_trace left fits first (endpoint_loans left fits) copied,
          copy_trace right peer first' (endpoint_loans right peer) copied']
        simp only [destinationEndpoint, targetRegion, out, pub.endpoint]
      · rw [beforeP, beforeP']
        simp only [packetTrace, lengthAddress, out]
      · rw [copy_trace left fits second (data_loans left fits) sent,
          copy_trace right peer second' (data_loans right peer) sent']
        simp only [destinationData, recordLoan, byteList, out, pub.scratch, pub.length]
    · rw [if_neg fits] at leftTail
      rw [if_neg (fun h => fits (upper.mpr h))] at rightTail
      exact ⟨leftTail.1.trans rightTail.1.symm, leftTail.2.2.1.trans rightTail.2.2.1.symm,
        leftTail.2.1.trans rightTail.2.1.symm, leftTail.2.2.2.trans rightTail.2.2.2.symm⟩
  cases trace
  cases other
  simp only [Transcript.mk.injEq]
  exact ⟨starts, actions, middle.1, middle.2.1, middle.2.2.1, middle.2.2.2, ends⟩

end Discv5.SendPacket.RISCV64
