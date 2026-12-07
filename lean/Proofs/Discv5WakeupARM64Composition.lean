import Proofs.Discv5WakeupARM64ReadLoans
import Proofs.Discv5WakeupARM64Deterministic
import Proofs.Discv5WakeupARM64Payload
import Proofs.Discv5ActionARM64Reserve

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access offset_in read32_agrees write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)

abbrev CheckedAction := Equal Discv5.Action.ARM64.requirements

def nestedStack (s : State) : Region := Discv5.Action.ARM64.frame (actionBoundary s)
def outputLoan (s : State) : Region := Discv5.Action.ARM64.loan (actionBoundary s)
def timerState (s : State) : Region := ⟨statePointer s, 233136 + 32 * 152⟩
def timerDescriptor (s : State) : Region := ⟨scratchStateField (s.readReg64 .x0), 8⟩
def wrapperBoundary (s : State) (a : Address) : Prop := (stack s).Contains a ∨ (callerCode s).Contains a

/-- The scheduler lends stable timer inputs and a private frame. The nested
reservation receives the independently specified action ABI at the real call
boundary. Both writable nested ranges exclude the caller's frame and code. -/
structure Entry (actual : Nat) (s : State) : Prop where
  frame : FrameEntry s
  reads : ReadLoans s
  action : Discv5.Action.ARM64.Entry actual (actionBoundary s)
  actionScratchOutside : Away (stack s) (Discv5.Action.ARM64.scratchField s) 8
  timerStateValid : (timerState s).Valid
  timerDescriptorValid : (timerDescriptor s).Valid
  below : 12192 ≤ s.pc.toNat
  wrapperApart : ∀ a, wrapperBoundary s a → ¬ (nestedStack s).Contains a ∧ ¬ (outputLoan s).Contains a
  continuationAligned : (continuation s).toNat % 4 = 0
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationOutsideNested : ¬ (Discv5.Action.ARM64.callerCode (actionBoundary s)).Contains (continuation s) ∧
    ¬ (Discv5.Action.ARM64.calleeCode (actionBoundary s)).Contains (continuation s)

theorem actionBoundary_memory (s : State) : (actionBoundary s).mem = (Discv5.Bucket.ARM64.pushed s 6).mem := by
  simp only [actionBoundary, Discv5.Action.ARM64.writeAt, State.writeReg64, State.setPC]

theorem allocation_metadata {actual : Nat} {s : State} (entry : Entry actual s) :
    Discv5.Action.ARM64.buffer (actionBoundary s) = Discv5.Action.ARM64.buffer s ∧
    Discv5.Action.ARM64.capacity (actionBoundary s) = Discv5.Action.ARM64.capacity s ∧
    Discv5.Action.ARM64.used (actionBoundary s) = Discv5.Action.ARM64.used s := by
  open Discv5.Action.ARM64 in
  let a := actionBoundary s
  have buf : buffer a = buffer s := by
    unfold buffer
    have scratch : scratchField a = scratchField s := rfl
    rw [scratch]
    change (actionBoundary s).mem.read64 _ = _
    rw [actionBoundary_memory]
    exact spilled_read64 entry.frame entry.actionScratchOutside
  have valid := borrow_valid entry.action
  have min := entry.action.usedFits
  rw [← entry.action.sizeHeader] at min
  have outside (j : Nat) (fits : j < capacity a) :
      ¬ (stack s).Contains (buffer a + BitVec.ofNat 64 j) := fun hit =>
    (entry.wrapperApart _ (.inl hit)).2 (offset_in valid fits)
  have readMetadata (off : Nat) (fits : off + 8 ≤ capacity a) :
      a.mem.read64 (buffer a + BitVec.ofNat 64 off) =
        s.mem.read64 (buffer a + BitVec.ofNat 64 off) := by
    change (actionBoundary s).mem.read64 _ = _
    rw [actionBoundary_memory]
    apply spilled_read64 entry.frame
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside _ (by omega)
  have size : 24 ≤ capacity a := by
    change Action.bufferHeader + used a ≤ capacity a at min
    unfold Action.bufferHeader at min
    omega
  refine ⟨buf, ?_, ?_⟩
  · have raw := readMetadata 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at raw
    unfold capacity
    rw [raw, buf]
  · have raw := readMetadata 16 (by omega)
    unfold used countField
    change (a.mem.read64 (buffer a + BitVec.ofNat 64 16)).toNat =
      (s.mem.read64 (buffer s + BitVec.ofNat 64 16)).toNat
    rw [raw, buf]

structure Transcript where
  before : List Access
  action : Discv5.Action.ARM64.Transcript
  after : List Access

def Transcript.body (trace : Transcript) : List Access := trace.before ++ trace.after
def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.action.length

inductive Completed (s : State) : State → Transcript → Prop where
  | returned {a b t : State} {before after : List Access} {action : Discv5.Action.ARM64.Transcript} :
    Replay s.pc (continuation s) s before a →
    a.pc = actionPC s.pc → a.readReg64 .lr = actionResume s.pc →
    Discv5.Action.ARM64.Completed a b action →
    Replay s.pc (continuation s) b after t → t.pc = continuation s →
    Completed s t ⟨before, action, after⟩

theorem ActionView.frame {s a : State} (view : ActionView a (actionBoundary s)) :
    Discv5.Action.ARM64.frame a = nestedStack s := by
  unfold nestedStack Discv5.Action.ARM64.frame
  rw [view.stack]

theorem ActionView.loan {s a : State} (view : ActionView a (actionBoundary s)) :
    Discv5.Action.ARM64.loan a = outputLoan s := by
  unfold outputLoan Discv5.Action.ARM64.loan Discv5.Action.ARM64.capacity Discv5.Action.ARM64.buffer
    Discv5.Action.ARM64.scratchField
  rw [view.scratch, view.mem]

private theorem contains_offset {r : Region} {a : Address} (inside : r.Contains a) :
    ∃ i < r.size, a = r.base + BitVec.ofNat 64 i := by
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size at inside
  let i := a.toNat - r.base.toNat
  have aBound := a.isLt
  have fit : i < 2^64 := by unfold i; omega
  have sum : r.base.toNat + i < 2^64 := by unfold i; omega
  refine ⟨i, by unfold i; omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_add_of_lt (by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] using sum),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  unfold i
  omega

theorem written_within {actual : Nat} {s : State} (entry : Discv5.Action.ARM64.Entry actual s)
    (fit : Discv5.Action.ARM64.size s ≤ Discv5.Action.ARM64.available s) :
    ∀ addr, Discv5.Action.ARM64.WrittenByAppend s addr → (Discv5.Action.ARM64.loan s).Contains addr := by
  open Discv5.Action.ARM64 in
  intro addr changed
  rcases changed with count | out
  · obtain ⟨i, hi, rfl⟩ := contains_offset count
    change i < 8 at hi
    unfold countField
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (borrow_valid entry) (by
      change 16 + i < capacity s
      rw [entry.sizeHeader]
      have := entry.usedFits
      unfold Action.bufferHeader at this
      omega)
  · obtain ⟨i, hi, rfl⟩ := contains_offset out
    exact allocated_output entry fit i hi

theorem result_keeps {actual : Nat} {a b : State} (entry : Discv5.Action.ARM64.Entry actual a)
    (result : Discv5.Action.ARM64.Result a b) {addr : Address}
    (outsideFrame : ¬ (Discv5.Action.ARM64.frame a).Contains addr)
    (outsideLoan : ¬ (Discv5.Action.ARM64.loan a).Contains addr) :
    b.mem.cells addr = a.mem.cells addr := by
  open Discv5.Action.ARM64 in
  by_cases fits : size a ≤ available a
  · have eq : Action.reference (capacity a) (used a) (size a) (Discv5.Action.ARM64.kind a) = some _ := Action.reference_fits fits
    unfold Result at result
    rw [eq] at result
    exact result.2.2.2 addr outsideFrame (fun write => outsideLoan (written_within entry fits _ write))
  · have eq : Action.reference (capacity a) (used a) (size a) (Discv5.Action.ARM64.kind a) = none :=
      Action.reference_short (Nat.lt_of_not_ge fits)
    unfold Result at result
    rw [eq] at result
    exact result.2 addr outsideFrame

theorem wrapper_after_action {actual : Nat} {s a b : State} (entry : Entry actual s)
    (view : ActionView a (actionBoundary s))
    (cells : ∀ addr, ¬ (Discv5.Action.ARM64.frame a).Contains addr →
      ¬ (Discv5.Action.ARM64.loan a).Contains addr → b.mem.cells addr = a.mem.cells addr)
    (perms : ∀ addr, b.mem.perm addr = a.mem.perm addr) :
    SavedFrame s b.mem := by
  have mem : a.mem = spilled s := view.mem.trans (pushed_memory s)
  have unchanged {addr : Address} (isWrapper : wrapperBoundary s addr) :
      b.mem.cells addr = (spilled s).cells addr := by
    have disjoint := entry.wrapperApart addr isWrapper
    rw [← mem]
    apply cells addr
    · rw [view.frame]
      exact disjoint.1
    · rw [view.loan]
      exact disjoint.2
  have equalPermissions : ∀ addr, b.mem.perm addr = (spilled s).perm addr := by
    intro addr
    rw [← mem]
    exact perms addr
  have allPermissions (test : Option Perm → Bool) (addr : Address) (n : Nat) :
      b.mem.allPerm test addr n = (spilled s).allPerm test addr n := by
    induction n generalizing addr with
    | zero => rfl
    | succ n ih =>
      unfold Memory.allPerm
      rw [equalPermissions, ih]
  have image : ImageLoaded s.pc (spilled s) :=
    caller_image_after_pushes entry.frame (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨align, executable, bytes⟩ := image i
    refine ⟨align, ?_, Eq.trans (read32_agrees ?_) bytes⟩
    · change b.mem.allPerm _ _ _ = true
      rwa [allPermissions]
    · intro j fit
      apply unchanged
      apply Or.inr
      unfold sitePC
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply offset_in entry.frame.codeValid
      change 4 * i.val + j < 164
      have := i.isLt
      omega
  · intro k within
    apply read64_congr
    intro i hi
    apply unchanged
    apply Or.inl
    unfold Discv5.Bucket.ARM64.slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply offset_in (stack_valid entry.frame)
    change 8 * k + i < 96
    omega
  · intro k within
    apply readable_congr _ (saved_readable entry.frame 6 within)
    intro i hi
    apply unchanged
    apply Or.inl
    unfold Discv5.Bucket.ARM64.slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply offset_in (stack_valid entry.frame)
    change 8 * k + i < 96
    omega

theorem SavedFrame.writePayload {actual : Nat} {s : State} {m : Memory} (known : SavedFrame s m)
    (entry : Entry actual s) (p wake : Address) (within : Span (outputLoan s) p 8) :
    SavedFrame s (m.write64 p wake) := by
  have stable (addr : Address) (body : wrapperBoundary s addr) :
      (m.write64 p wake).cells addr = m.cells addr := by
    rw [write64_bytes]
    apply writeBytes_outside
    intro hit
    obtain ⟨i, fit, rfl⟩ := hit
    exact (entry.wrapperApart _ body).2 (within i (by simpa [Discv5.Bucket.ARM64.wordBytes] using fit))
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨align, x, opcode⟩ := known.loaded i
    refine ⟨align, ?_, Eq.trans (read32_agrees ?_) opcode⟩
    · unfold Memory.canExec
      rw [write64_bytes, Discv5.Copy.ARM64.writeBytes_allPerm]
      exact x
    · intro j fit
      apply stable
      apply Or.inr
      unfold sitePC
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply offset_in entry.frame.codeValid
      change 4 * i.val + j < 164
      have := i.isLt
      omega
  · intro k fit
    refine (read64_congr ?_).trans (known.words k fit)
    intro i hi
    apply stable
    apply Or.inl
    unfold Discv5.Bucket.ARM64.slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply offset_in (stack_valid entry.frame)
    change 8 * k + i < 96
    omega
  · intro k fit
    rw [write64_bytes]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ (known.grants k fit)

theorem payload_frame {s : State} {actual : Nat} {b : State} (entry : Entry actual s)
    (before : SavedFrame s b.mem)
    (within : b.readReg64 .x0 ≠ 0#64 → Span (outputLoan s) (payloadAddress b) 8) :
    SavedFrame s (afterPayload s.pc b).mem := by
  unfold afterPayload
  split
  · exact before
  · rename_i successful
    exact before.writePayload entry _ _ (within successful)

theorem ActionView.values {s a : State} (view : ActionView a (actionBoundary s)) :
    Discv5.Action.ARM64.capacity a = Discv5.Action.ARM64.capacity (actionBoundary s) ∧
      Discv5.Action.ARM64.used a = Discv5.Action.ARM64.used (actionBoundary s) ∧
      Discv5.Action.ARM64.output a = Discv5.Action.ARM64.output (actionBoundary s) ∧
      Discv5.Action.ARM64.countField a = Discv5.Action.ARM64.countField (actionBoundary s) := by
  open Discv5.Action.ARM64 in
  have sameBuffer : buffer a = buffer (actionBoundary s) := by unfold buffer scratchField; rw [view.mem, view.scratch]
  have sameCount : countField a = countField (actionBoundary s) := by unfold countField; rw [sameBuffer]
  have sameUsed : used a = used (actionBoundary s) := by unfold used; rw [sameCount, view.mem]
  refine ⟨?_, sameUsed, ?_, sameCount⟩
  · unfold capacity
    rw [sameBuffer, view.mem]
  · unfold output
    rw [sameUsed, sameBuffer]

end Discv5.Wakeup.ARM64
