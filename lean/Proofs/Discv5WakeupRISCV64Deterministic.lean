import Proofs.Discv5WakeupRISCV64PayloadValue

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

structure Transcript where
  before : List Access
  action : Discv5.Action.RISCV64.Transcript
  after : List Access

def Transcript.length (trace : Transcript) : Nat := trace.before.length + trace.action.length + trace.after.length

/-- A call consists of ordinary wakeup instructions, one nested Action call,
then the wrapper instructions up to the original return address. -/
inductive Completed (base : Address) (s : Machine) : Machine → Transcript → Prop where
  | returned {a b t : Machine} {before after : List Access} {action : Discv5.Action.RISCV64.Transcript} :
      Replay base (link s) s before a → a.regs.get? .PC = some (target base) →
      Discv5.Action.RISCV64.Completed (target base) a b action →
      Replay base (link s) b after t → t.regs.get? .PC = some (link s) →
      Completed base s t ⟨before, action, after⟩

theorem site_inside {p : Placement} {s : Machine} {base : Address} {i : Site}
    (entry : FrameEntry p s base) (member : i ∈ sites) : (callerCode base).Contains (base + BitVec.ofNat 64 i.offset) := by
  have span := Discv5.Action.RISCV64.region_span entry.callerValid (off := i.offset) (n := 1) (by
    have small := (geometry member).2
    change i.offset + 4 ≤ 142 at small
    change i.offset + 1 ≤ 142
    omega) 0 (by decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span

private theorem same_site {a b : Site} {base : Address} (one : a ∈ sites) (two : b ∈ sites)
    (samePC : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  have unique : (sites.map (·.offset)).Nodup := by decide +kernel
  have aSmall : a.offset < 142 := by have h := (geometry one).2; change a.offset + 4 ≤ 142 at h; omega
  have bSmall : b.offset < 142 := by have h := (geometry two).2; change b.offset + 4 ≤ 142 at h; omega
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp samePC)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show b.offset < 2^64 by omega)] at same
  have distinct := List.pairwise_iff_getElem.mp (List.pairwise_map.mp unique)
  obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp one
  obtain ⟨j, hj, atJ⟩ := List.mem_iff_getElem.mp two
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · have ex := distinct i j hi hj lt
    rw [atI, atJ] at ex
    exact (ex same).elim
  · exact atI.symm.trans atJ
  · have ex := distinct j i hj hi gt
    rw [atI, atJ] at ex
    exact (ex same.symm).elim

def ReplayExit (base stop : Address) (s : Machine) : Prop :=
  ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop →
    s.regs.get? .PC ≠ some (base + BitVec.ofNat 64 site.offset)

theorem Replay.deterministic {base stop : Address} {s t u : Machine} {a b : List Access}
    (one : Replay base stop s a t) (two : Replay base stop s b u)
    (left : ReplayExit base stop t) (right : ReplayExit base stop u) : t = u ∧ a = b := by
  induction one generalizing u b with
  | done =>
    cases two with
    | done => exact ⟨rfl, rfl⟩
    | next site member pc inside _ _ _ _ => exact (left site member inside pc).elim
  | next site member pc inside _ _ effect _ ih =>
    cases two with
    | done => exact (right site member inside pc).elim
    | next other otherMem otherPC _ _ _ otherEffect rest =>
      have equal := same_site member otherMem (Option.some.inj (pc.symm.trans otherPC))
      cases equal
      cases effect.symm.trans otherEffect
      obtain ⟨state, trace⟩ := ih rest left right
      exact ⟨state, congrArg (_ :: ·) trace⟩

theorem replay_exit {p : Placement} {s t : Machine} {base dest : Address}
    (entry : FrameEntry p s base) (pc : t.regs.get? .PC = some dest)
    (outside : ¬(callerCode base).Contains dest) : ReplayExit base (link s) t := by
  intro site member _ matchPC
  have equal := Option.some.inj (matchPC.symm.trans pc)
  exact outside (equal ▸ site_inside entry member)

theorem return_exit {base stop : Address} {s : Machine} (pc : s.regs.get? .PC = some stop) :
    ReplayExit base stop s := fun _ _ before equal => before (Option.some.inj (equal.symm.trans pc))

/-- The wrapper's first complete return is unique in both state and transcript. -/
theorem completed_unique {p : Placement} {actual : Nat} {initial : Machine} {base : Address}
    (entry : FrameEntry p initial base) (data : CallEntryData p actual initial base)
    (values : SavedValues initial) (aligned : Sail.BitVec.access (target base) 0 = 0#1) :
    ∃ t trace, Completed base initial t trace ∧
      ∀ u other, Completed base initial u other → u = t ∧ other = trace := by
  obtain ⟨before, after, actionTrace, t, result, body, leading, frame, sp, ra, arg, kind, size, memory,
    callee, action, actionResult, outReg, trailing, bodyEq, finalFrame, finalPC, finalRA, finalResult,
    savedMinimum, savedState, savedScratch, finalSP, zeroMem, patchMem⟩ := run entry data values aligned
  let leadingTrace := prologueTrace base initial ++ [event base 5] ++
    computeTrace p (preparedState p base initial values) base (scratch initial) (statePointer p initial) ++
      [event base 30, event base 31, event base 32, event base 33]
  refine ⟨t, ⟨leadingTrace, actionTrace, body⟩, .returned leading callee.pc action trailing finalPC, ?_⟩
  intro u other complete
  cases complete with
  | returned beforeRun beforePC called afterRun returnedPC =>
    have leftExit := replay_exit entry beforePC data.targetOutside
    have rightExit := replay_exit entry callee.pc data.targetOutside
    obtain ⟨sameBefore, sameLeading⟩ := beforeRun.deterministic leading leftExit rightExit
    subst sameBefore
    have contract := RISCV64.discv5_action.equal
    obtain ⟨w, events, _, _, unique⟩ := contract.termination p actual _ (target base) callee
    obtain ⟨aEq, aTrace⟩ := unique _ _ called
    obtain ⟨bEq, bTrace⟩ := unique _ _ action
    have sameAfter := aEq.trans bEq.symm
    have sameAction := aTrace.trans bTrace.symm
    subst sameAfter
    obtain ⟨sameFinal, sameTrailing⟩ := afterRun.deterministic trailing (return_exit returnedPC) (return_exit finalPC)
    exact ⟨sameFinal, by simp only [sameLeading, sameAction, sameTrailing, leadingTrace]⟩

end Discv5.Wakeup.RISCV64
