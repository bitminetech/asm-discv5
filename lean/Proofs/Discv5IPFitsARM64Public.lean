import Proofs.Discv5IPFitsARM64Functional

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline

theorem PublicEq.candidate_eq {a b : State} (same : PublicEq a b) :
    ARM64.candidate a = ARM64.candidate b := same.candidate

theorem PublicEq.slotList {a b : State} (same : PublicEq a b) : ARM64.slotList a = ARM64.slotList b := by
  unfold ARM64.slotList
  apply congrArg List.ofFn
  funext i
  exact same.slots i.val i.isLt

theorem PublicEq.result {a b : State} (same : PublicEq a b) : ARM64.result a = ARM64.result b := by
  change reference (ARM64.policy a) (ARM64.candidate a) (a.readReg64 .x2) (a.readReg64 .x3) (ARM64.slotList a) =
    reference (ARM64.policy b) (ARM64.candidate b) (b.readReg64 .x2) (b.readReg64 .x3) (ARM64.slotList b)
  rw [same.policy, same.candidate_eq, same.bucket, same.excluded, same.slotList]

/-- An admission result and the caller's return address are determined by the public
routing view. The two caller frames may contain different private bytes. -/
theorem public_result {a b af bf : State} {left right : List Access} (same : PublicEq a b)
    (first : VerifiedRun a af left) (second : VerifiedRun b bf right) :
    af.readReg64 .x0 = bf.readReg64 .x0 ∧ af.pc = bf.pc :=
  ⟨first.result.trans (same.result.trans second.result.symm),
    first.restored.returnPC.trans (same.returnPC.trans second.restored.returnPC.symm)⟩

private theorem slot_geometry {a b : State} (same : PublicEq a b) (i : Nat) :
    slotBase a i = slotBase b i := by
  simp [slotBase, tableBase, same.stateBase]

private theorem prepare_observations {a b : State} (same : PublicEq a b) : prepareTrace a = prepareTrace b := by
  have frame : (Discv5.Bucket.ARM64.stack a).base = (Discv5.Bucket.ARM64.stack b).base := by
    change a.sp - 96#64 = b.sp - 96#64
    rw [same.sp]
  have saves (n : Nat) : Discv5.Bucket.ARM64.saveTrace a n = Discv5.Bucket.ARM64.saveTrace b n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Discv5.Bucket.ARM64.saveTrace, ih, same.pc, frame]
  simp [prepareTrace, Discv5.Bucket.ARM64.setupTrace, saves, same.pc, same.context, frame]

private theorem finish_observations {a b : State} (same : PublicEq a b) : finishTrace a = finishTrace b := by
  have frame : (stack a).base = (stack b).base := by simp [stack, same.sp]
  have restores (n : Nat) : restoreTrace a n = restoreTrace b n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [restoreTrace, restoreEvent, ih, same.pc, frame]
  simp [finishTrace, restores, same.pc, frame]

private theorem count_observations {a b : State} (same : PublicEq a b) {i : Nat} (listed : i < slots) :
    slotRoundTrace a i = slotRoundTrace b i := by
  have slotEq := same.slots i listed
  have p := slot_geometry same i
  have frame : (stack a).base = (stack b).base := by simp [stack, same.sp]
  simp [slotRoundTrace, slotGateTrace, slotPrefixTrace, slotLANGateTrace, slotLANTrace, countTrace, advanceTrace,
    eligible, matchesPrefix, countsLAN, inBucket, p, frame, same.pc, same.candidateBase, same.stateBase,
    same.excluded, same.bucket, same.candidate_eq, same.policy, slotEq]

private theorem scan_observations {a b : State} (same : PublicEq a b) (fuel i : Nat)
    (bound : i + fuel ≤ slots) : scanTrace a i fuel = scanTrace b i fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [scanTrace, count_observations same (show i < slots by omega),
      ih (i + 1) (by omega)]

theorem PublicEq.observations {a b : State} (same : PublicEq a b) : callTrace a = callTrace b := by
  have counts : slotFold a 0 (0, 0) = slotFold b 0 (0, 0) := by
    simp only [slotFold, same.slotList, same.policy, same.candidate_eq, same.bucket, same.excluded]
  have frame : (stack a).base = (stack b).base := by simp [stack, same.sp]
  simp [callTrace, prepare_observations same, limitsTrace, limitsDisabled, acceptTrace, lanTrace,
    bypassLAN, policyTrace, startTrace, scan_observations same ARM64.slots 0 (by simp), gatesTrace,
    limitBranchTrace, finish_observations same, counts, frame, same.pc, same.stateBase, same.policy,
    same.candidateBase, same.candidate_eq]

theorem public_trace {a b af bf : State} {left right : List Access} (same : PublicEq a b)
    (first : VerifiedRun a af left) (second : VerifiedRun b bf right) :
    left = right ∧ af.pc = bf.pc :=
  ⟨first.observations.trans (same.observations.trans second.observations.symm),
    (public_result same first second).2⟩

end Discv5.IPFits.ARM64
