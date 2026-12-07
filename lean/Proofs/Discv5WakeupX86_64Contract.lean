import Requirements.Discv5WakeupX86_64
import Proofs.Discv5WakeupX86_64Execution
import Proofs.Discv5ActionX86_64Run

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 9500
set_option maxHeartbeats 1500000

theorem run_for {g : Grants} {extent : Nat} {s t : Cpu} {trace : Transcript}
    (checked : CheckedAction) (entry : Entry g extent s) (completed : Completed s t trace) :
    Nonempty (Run s t trace) := by
  obtain ⟨u, canonical, ⟨run⟩⟩ := complete_exists checked entry
  obtain ⟨rfl, rfl⟩ := completed_unique checked entry completed run.completed
  exact ⟨run⟩

theorem safe_run {g : Grants} {extent : Nat} {s t : Cpu} {trace : Transcript}
    (checked : CheckedAction) (entry : Entry g extent s) (run : Run s t trace) :
    Safe g s trace := by
  refine ⟨?_, run.callState, run.actionResult, run.atCall, run.action, ?_⟩
  · intro event member
    rcases List.mem_append.mp member with before | after
    · rw [run.first] at before
      exact before_granted entry event before
    · exact after_granted entry run event after
  · exact checked.memorySafety g extent _ _ _ (run.atCall.entry entry.action) run.action

private theorem actionObservedPC (s : Cpu) (i : Instr) :
    (Discv5.Action.X86_64.observe s i).pc = s.rip := by
  rcases i with ⟨code, len⟩
  cases code <;> try rfl
  case push width _ => cases width <;> rfl
  case pop width _ => cases width <;> rfl
  case call target => cases target <;> rfl
  case mov width dest src =>
    cases width <;> cases dest <;> cases src <;> try rfl
    case q.reg.reg =>
      rename_i dst highDst src highSrc
      cases highDst <;> cases highSrc <;> rfl
    case q.reg.mem =>
      rename_i dst highDst ea
      cases highDst <;> rfl
    case q.reg.imm =>
      rename_i dst highDst value
      cases highDst <;> rfl

private theorem observedPC (s : Cpu) (i : Instr) : (observe s i).pc = s.rip := by
  unfold observe
  split
  · rfl
  · exact actionObservedPC s i

private theorem zeroObservedPC (s : Cpu) (i : Instr) :
    (Discv5.Zero.X86_64.observe s i).fetch = s.rip := by
  unfold Discv5.Zero.X86_64.observe
  split <;> rfl

private theorem wrapper_first {base stop : Address} {s t : Cpu} {events : List Access}
    (ran : Replay base stop s events t) : ∀ e ∈ events, e.pc ≠ stop := by
  induction ran with
  | done => simp
  | next _ before _ _ ih =>
    intro e occurs
    rcases List.mem_cons.mp occurs with rfl | rest
    · simpa only [observedPC] using before
    · exact ih e rest

private theorem action_first {g : Grants} {extent : Nat} {s u t : Cpu}
    (entry : Discv5.Action.X86_64.Entry g extent s) {events : List Discv5.Action.X86_64.Access}
    (ran : Discv5.Action.X86_64.Replay s.rip (Discv5.Action.X86_64.continuation s) u events t) :
    ∀ e ∈ events, (Discv5.Action.X86_64.callerCode s).Contains e.pc := by
  induction ran with
  | done => simp
  | next _ _ fetch _ ih =>
    intro e occurs
    rcases List.mem_cons.mp occurs with rfl | rest
    · rw [actionObservedPC]
      exact Discv5.Action.X86_64.fetched_inside entry fetch
    · exact ih e rest

private theorem zero_first {base stop : Address} {s t : Cpu} {events : List Discv5.Zero.X86_64.Observation}
    (valid : (Region.mk base 11).Valid) (ran : Discv5.Zero.X86_64.Retires base stop s events t) :
    ∀ e ∈ events, (Region.mk base 11).Contains e.fetch := by
  induction ran with
  | done => simp
  | @next s final i tail _ _ fetch _ ih =>
    intro e occurs
    rcases List.mem_cons.mp occurs with rfl | rest
    · let off := (s.rip - base).toNat
      have listed : off ∈ Discv5.Zero.X86_64.offsets := by
        by_cases inRange : off ∈ Discv5.Zero.X86_64.offsets
        · exact inRange
        · change (if off ∈ Discv5.Zero.X86_64.offsets then _ else _) = _ at fetch
          simp only [if_neg inRange, reduceCtorEq] at fetch
      have small : ∀ x ∈ Discv5.Zero.X86_64.offsets, x < 11 := by decide +kernel
      have inside := Discv5.Bucket.X86_64.offset_in valid (small off listed)
      have pc : base + BitVec.ofNat 64 off = s.rip := by
        change base + BitVec.ofNat 64 (s.rip - base).toNat = s.rip
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [zeroObservedPC, ← pc]
      exact inside
    · exact ih e rest

private theorem nested_sites {g : Grants} {extent : Nat} {a b : Cpu} {trace : Discv5.Action.X86_64.Transcript}
    (allowed : Discv5.Action.X86_64.Entry g extent a) (ran : Discv5.Action.X86_64.Completed a b trace) :
    (∀ e ∈ trace.body, (Discv5.Action.X86_64.callerCode a).Contains e.pc) ∧
    (∀ e ∈ trace.child, (Discv5.Action.X86_64.childCode a).Contains e.fetch) := by
  cases ran with
  | rejected replay _ =>
    exact ⟨action_first allowed replay, by simp [Discv5.Action.X86_64.Transcript.child]⟩
  | appended before link _ zero after _ =>
    constructor
    · intro e occurs
      rcases List.mem_append.mp occurs with first | last
      · exact action_first allowed before e first
      · exact action_first allowed after e last
    · intro e occurs
      have valid := allowed.childValid
      unfold Discv5.Action.X86_64.childCode at valid
      rw [← link] at valid
      have hit := zero_first valid zero.1 e occurs
      rw [link] at hit
      exact hit

theorem first_return {g : Grants} {extent : Nat} {s t : Cpu} {trace : Transcript}
    (entry : Entry g extent s) (run : Run s t trace) : FirstReturn s trace := by
  have view := run.atCall
  have allowed := view.entry entry.action
  have caller : Discv5.Action.X86_64.callerCode run.callState = Discv5.Action.X86_64.callerCode (actionBoundary s) := by
    unfold Discv5.Action.X86_64.callerCode
    rw [view.ip]
  have child : Discv5.Action.X86_64.childCode run.callState = Discv5.Action.X86_64.childCode (actionBoundary s) := by
    unfold Discv5.Action.X86_64.childCode
    rw [view.ip]
  have wrapper : ∀ e ∈ trace.body, e.pc ≠ continuation s := by
    cases run.completed with
    | returned before _ _ _ after _ =>
      intro e occurs
      rcases List.mem_append.mp occurs with first | last
      · exact wrapper_first before e first
      · exact wrapper_first after e last
  obtain ⟨body, inner⟩ := nested_sites allowed run.action
  refine ⟨wrapper, ?_, ?_⟩
  · intro event member same
    have hit := body event member
    rw [caller, same] at hit
    exact entry.returnOutsideNested.1 hit
  · intro event member same
    have hit := inner event member
    rw [child, same] at hit
    exact entry.returnOutsideNested.2 hit

theorem observed {s t : Cpu} (result : Result s t) :
    recordObservation s t = advertisedRecord (expected s) := by
  unfold recordObservation advertisedRecord Result at *
  split at result
  · rename_i eq
    rw [eq]
    rfl
  · rename_i rec eq
    rw [eq]
    change some (PublishedRecord.mk _ _ _) = some (PublishedRecord.mk _ _ _)
    congr 1
    congr 1
    · exact result.2.1
    · funext index
      exact result.2.2.1 index.val index.isLt
    · exact result.2.2.2.1

theorem protected_footprint {g : Grants} {extent : Nat} {s t : Cpu} {trace : Transcript}
    (checked : CheckedAction) (entry : Entry g extent s) (run : Run s t trace) {p : Address} :
    Footprint s trace p → Protected s p := by
  intro hit
  rcases hit with wrapper | nested | final
  · rcases wrapper with ⟨observation, occurs, fetch | data⟩
    · have grant := (safe_run checked entry run).1 observation occurs
      obtain ⟨i, hi, rfl⟩ := fetch
      exact .inl (grant.1 i hi).1
    · have grant := (safe_run checked entry run).1 observation occurs
      obtain ⟨a, w, read | write, i, hi, rfl⟩ := data
      · exact .inr (.inl (grant.2.1 a w read i hi).1)
      · rcases (grant.2.2 a w write i hi).1 with stack | loan
        · exact .inr (.inl (.inl stack))
        · exact .inr (.inr (.inl loan))
  · let a := run.callState
    have view : ActionView a (actionBoundary s) := run.atCall
    have sameRet := view.samePublic.2.2.1
    have real : Discv5.Action.X86_64.Footprint a trace.action p := by
      unfold Discv5.Action.X86_64.Footprint at *
      rw [sameRet]
      exact nested
    have bound := (checked.concurrency.1 g extent a run.actionResult trace.action
      (view.entry entry.action) run.action p real)
    rcases bound with covered | resume
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      have caller : Discv5.Action.X86_64.callerCode a = Discv5.Action.X86_64.callerCode (actionBoundary s) := by
        unfold Discv5.Action.X86_64.callerCode
        rw [view.ip]
      have child : Discv5.Action.X86_64.childCode a = Discv5.Action.X86_64.childCode (actionBoundary s) := by
        unfold Discv5.Action.X86_64.childCode
        rw [view.ip]
      have ret : Discv5.Action.X86_64.returnSlot a = Discv5.Action.X86_64.returnSlot (actionBoundary s) := by
        unfold Discv5.Action.X86_64.returnSlot
        rw [view.stack]
      have scratch : Discv5.Action.X86_64.scratchLoan a = Discv5.Action.X86_64.scratchLoan (actionBoundary s) := by
        unfold Discv5.Action.X86_64.scratchLoan
        rw [view.samePublic.2.2.2.1]
      unfold Discv5.Action.X86_64.Protected Discv5.Action.X86_64.ReadZone at *
      rw [caller, child, view.nested, ret, scratch, view.loan] at covered
      exact covered
    · rw [resume, view.resume]
      exact .inl (Discv5.Bucket.X86_64.offset_in entry.frame.codeValid (by change 109 < 133; decide))
  · exact .inr (.inr (.inr (.inr final)))

end Discv5.Wakeup.X86_64
