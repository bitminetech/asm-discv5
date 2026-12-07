import Proofs.Discv5WakeupX86_64ReadLoans
import Proofs.Discv5ActionX86_64Reserve

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress read_write_word read_word_unchanged offset_in writeN_outside spills spillRegister)
open Discv5.Action.X86_64 (buffer_valid output_span region_subset count_span)

structure Transcript where
  before : List Access
  action : Discv5.Action.X86_64.Transcript
  after : List Access

def Transcript.body (trace : Transcript) : List Access := trace.before ++ trace.after
def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.action.length

inductive Completed (s : Cpu) : Cpu → Transcript → Prop where
  | returned {a b t : Cpu} {before after : List Access} {action : Discv5.Action.X86_64.Transcript} :
    Replay s.rip (continuation s) s before a →
    a.rip = actionPC s.rip → Discv5.Action.X86_64.continuation a = actionResume s.rip →
    Discv5.Action.X86_64.Completed a b action →
    Replay s.rip (continuation s) b after t → t.rip = continuation s →
    Completed s t ⟨before, action, after⟩

theorem ActionView.loan {s a : Cpu} (view : ActionView a (actionBoundary s)) :
    Discv5.Action.X86_64.loan a = outputLoan s := by
  unfold outputLoan Discv5.Action.X86_64.loan
  rw [view.samePublic.2.2.2.2.1, view.samePublic.2.2.2.2.2.1]

theorem ActionView.nested {s a : Cpu} (view : ActionView a (actionBoundary s)) :
    Discv5.Action.X86_64.stack a = nestedStack s := by
  unfold nestedStack Discv5.Action.X86_64.stack
  rw [view.stack]

theorem ActionView.resume {s a : Cpu} (view : ActionView a (actionBoundary s)) :
    Discv5.Action.X86_64.continuation a = actionResume s.rip := by
  unfold Discv5.Action.X86_64.continuation
  rw [view.memory, view.stack]
  exact read_write_word _ _ _

theorem action_written_within {g : Grants} {extent : Nat} {a : Cpu}
    (entry : Discv5.Action.X86_64.Entry g extent a)
    (fits : Discv5.Action.X86_64.size a ≤ Discv5.Action.X86_64.available a) :
    ∀ p, Discv5.Action.X86_64.ResultBytes a p → (Discv5.Action.X86_64.loan a).Contains p := by
  intro p changed
  rcases changed with count | output
  · exact region_subset (count_span entry) p count
  · exact region_subset (output_span entry fits) p output

theorem action_keeps {g : Grants} {extent : Nat} {a b : Cpu}
    (entry : Discv5.Action.X86_64.Entry g extent a) (result : Discv5.Action.X86_64.Result a b)
    {addr : Address} (outsideStack : ¬ (Discv5.Action.X86_64.stack a).Contains addr)
    (outsideLoan : ¬ (Discv5.Action.X86_64.loan a).Contains addr) :
    b.mem.read addr = a.mem.read addr := by
  open Discv5.Action.X86_64 in
  by_cases fits : size a ≤ available a
  · have eq : Action.reference (capacity a) (used a) (size a) (Discv5.Action.X86_64.kind a) = some _ :=
      Action.reference_fits fits
    unfold Discv5.Action.X86_64.Result at result
    rw [eq] at result
    exact result.2.2.2 addr outsideStack (fun written => outsideLoan (action_written_within entry fits addr written))
  · have eq : Action.reference (capacity a) (used a) (size a) (Discv5.Action.X86_64.kind a) = none :=
      Action.reference_short (Nat.lt_of_not_ge fits)
    unfold Discv5.Action.X86_64.Result at result
    rw [eq] at result
    exact result.2 addr outsideStack

theorem wrapper_after_action {g : Grants} {extent : Nat} {s a b : Cpu} (entry : Entry g extent s)
    (view : ActionView a (actionBoundary s)) (result : Discv5.Action.X86_64.Result a b)
    {addr : Address} (owned : wrapperRead s addr) : b.mem.read addr = (actionBoundary s).mem.read addr := by
  obtain ⟨away, loan⟩ := entry.writableApart addr owned
  rw [← view.memory]
  exact action_keeps (view.entry entry.action) result (view.nested ▸ away) (view.loan ▸ loan)

theorem continuation_off_stack {s : Cpu} (entry : FrameEntry s) {addr : Address}
    (inside : (returnSlot s).Contains addr) : ¬ (stack s).Contains addr := by
  have ret : s.regs.rsp.toNat ≤ addr.toNat := inside.1
  have low := entry.stackLower
  intro hit
  have upper : addr.toNat < (s.regs.rsp - 64#64).toNat + 64 := hit.2
  rw [BitVec.toNat_sub_of_le low] at upper
  change addr.toNat < s.regs.rsp.toNat - 64 + 64 at upper
  omega

theorem wrapper_image {s : Cpu} {mem : Mem} (entry : FrameEntry s)
    (keeps : ∀ p, wrapperRead s p → mem.read p = (actionBoundary s).mem.read p) :
    ImageLoaded s.rip mem := by
  apply current_image entry
  intro p hit
  exact (keeps p (.inl hit)).trans (call_bytes_outside entry (entry.codeStackApart p hit))

theorem return_word {s : Cpu} {mem : Mem} (entry : FrameEntry s)
    (keeps : ∀ p, wrapperRead s p → mem.read p = (actionBoundary s).mem.read p) :
    mem.readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i inside
  have within := offset_in entry.returnValid inside
  exact (keeps _ (.inr (.inl within))).trans
    (call_bytes_outside entry (continuation_off_stack entry within))

theorem saved_words {s : Cpu} {mem : Mem} (entry : FrameEntry s)
    (keeps : ∀ p, wrapperRead s p → mem.read p = (actionBoundary s).mem.read p) :
    ∀ j < 6, mem.readSize .q (spillAddress s (j+1)) = s.regs.get (spillRegister j) := by
  intro j within
  rw [← saved_spill entry 6 (by decide) within]
  apply read_word_unchanged
  intro i inside
  rw [keeps _ (.inr (.inr (spill_span entry (by omega) (by omega) i inside)))]
  change ((spills s 6).writeSize .q (spillAddress s 8) (actionResume s.rip)).read
      (spillAddress s (j+1) + BitVec.ofNat 64 i) = _
  unfold Mem.writeSize
  exact writeN_outside _ _ _ _ 8 (separate_spills entry (by omega) (by decide) (by omega) i inside)

theorem site_canonical {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (i : Site) : canonical (sitePC s.rip i) = true :=
  (entry.execCode _ (offset_in entry.frame.codeValid
    ((by decide +kernel : ∀ j : Site, offsets[j.val]! < 133) i))).2

theorem payload_owned {g : Grants} {extent : Nat} {a b : Cpu}
    (entry : Discv5.Action.X86_64.Entry g extent a) (result : Discv5.Action.X86_64.Result a b)
    (size : Discv5.Action.X86_64.size a = 24) (allocated : b.regs.rax ≠ 0#64) :
    Span (Discv5.Action.X86_64.loan a) (payloadAddress b) 8 := by
  open Discv5.Action.X86_64 in
  by_cases fits : Discv5.Action.X86_64.size a ≤ available a
  · have eq : Action.reference (capacity a) (used a) (Discv5.Action.X86_64.size a) (Discv5.Action.X86_64.kind a) = some _ := Action.reference_fits fits
    unfold Discv5.Action.X86_64.Result at result
    rw [eq] at result
    intro i hi
    unfold payloadAddress
    rw [result.1]
    change (loan a).Contains (output a + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact output_span entry fits (16+i) (by omega)
  · unfold Discv5.Action.X86_64.Result at result
    rw [Action.reference_short (Nat.lt_of_not_ge fits)] at result
    exact False.elim (allocated result.1)

theorem action_run {g : Grants} {extent : Nat} {s : Cpu} (checked : CheckedAction)
    (entry : Entry g extent s)
    (targetCanonical : canonical (actionPC s.rip) = true) :
    ∃ a b u trace, Replay s.rip (continuation s) s (preCallTrace s) a ∧
      ActionView a (actionBoundary s) ∧ a.regs.rsi = kind ∧
      a.regs.rbp = expectedDeadline s ∧
      Discv5.Action.X86_64.Completed a b trace ∧
      trace.length ≤ 64 ∧
      Discv5.Action.X86_64.Result a b ∧
      b.regs.rbp = expectedDeadline s ∧
      Replay s.rip (continuation s) b (payloadTrace s.rip b) u ∧
      ReturnReady s u ∧
      u.mem = (if b.regs.rax = 0#64 then b.mem else b.mem.writeSize .q (payloadAddress b) b.regs.rbp) ∧
      u.regs.rax = b.regs.rax ∧ SystemPreserved s u := by
  obtain ⟨a, before, view, kindReg, deadline, prior⟩ :=
    pre_call entry.frame (site_canonical entry) targetCanonical
  have admissible := view.entry entry.action
  have size : Discv5.Action.X86_64.size a = 24 := by
    unfold Discv5.Action.X86_64.size
    rw [view.size]
    rfl
  obtain ⟨b, trace, nested, bound, _⟩ := checked.termination g extent a admissible
  have result := checked.reference g extent a b trace admissible nested
  obtain ⟨resume, live, stackReg, preserved⟩ := checked.abi g extent a b trace admissible nested
  rw [view.resume] at resume
  have next : b.rip = sitePC s.rip 29 := resume
  have bp := (preserved .rbp (by simp)).trans (deadline.trans (projected_deadline entry))
  have sp : b.regs.rsp = spillAddress s 7 := by
    rw [stackReg, view.stack]
    change spillAddress s 8 + 8#64 = spillAddress s 7
    rw [← Discv5.Bucket.X86_64.spill_one_less s 7, BitVec.sub_add_cancel]
  have keeps (p : Address) (inside : wrapperRead s p) :
      b.mem.read p = (actionBoundary s).mem.read p := wrapper_after_action entry view result inside
  have internal : ∀ i : Site, sitePC s.rip i ≠ continuation s := by
    intro i eq
    have fits := (by decide +kernel : ∀ j : Site, offsets[j.val]! < 133) i
    exact entry.frame.returnOutside (eq ▸ offset_in entry.frame.codeValid fits)
  have cursor : Cursor s.rip (continuation s) 29 b :=
    ⟨wrapper_image entry.frame keeps, live, next, internal⟩
  obtain ⟨u, payload, here, running, rsp, rax, memory, final⟩ := publish cursor (site_canonical entry 32)
  have kept (p : Address) (owns : wrapperRead s p) : u.mem.read p = (actionBoundary s).mem.read p := by
    rw [memory]
    by_cases fail : b.regs.rax = 0#64
    · simpa only [if_pos fail] using keeps p owns
    · rw [if_neg fail]
      unfold Mem.writeSize
      rw [writeN_outside, keeps p owns]
      intro i hi eq
      have inLoan := payload_owned admissible result size fail i hi
      rw [view.loan] at inLoan
      exact (entry.writableApart p owns).2 (eq ▸ inLoan)
  have finalReady : ReturnReady s u :=
    ⟨here, running, rsp.trans sp, wrapper_image entry.frame kept, return_word entry.frame kept,
      saved_words entry.frame kept⟩
  have system : SystemPreserved a b := by
    obtain ⟨df, fs, gs, oracle⟩ := checked.effects g extent a b trace admissible nested
    exact ⟨df, fs, gs, oracle⟩
  rw [size] at bound
  exact ⟨a,b,u,trace,before,view,kindReg,deadline.trans (projected_deadline entry),nested,bound,
    result,bp,payload,finalReady,memory,rax,prior.trans (system.trans final)⟩

end Discv5.Wakeup.X86_64
