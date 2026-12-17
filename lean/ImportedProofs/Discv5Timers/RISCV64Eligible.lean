import ImportedProofs.Discv5Timers.RISCV64Decisions
import Proofs.Discv5TimersRISCV64Segments
import Proofs.Discv5TimersRISCV64Calls

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Held (s t : Machine) : Prop where
  memory : t.mem = s.mem
  stackEq : t.regs.get? .x2 = s.regs.get? .x2
  stateEq : t.regs.get? .x9 = s.regs.get? .x9
  slotEq : t.regs.get? .x18 = s.regs.get? .x18
  countEq : t.regs.get? .x19 = s.regs.get? .x19
  nowEq : t.regs.get? .x20 = s.regs.get? .x20
  bestEq : t.regs.get? .x21 = s.regs.get? .x21
  scratchEq : t.regs.get? .x26 = s.regs.get? .x26

def eligibilityTrace (base slot : Word) (node : Peer) : List Access :=
  let first := presenceTrace base slot ++ forPeerTrace base
  if node.marker = 1 then
    let second := pendingTrace base slot ++ isPendingTrace base
    if node.pending = 0 then first ++ second ++ (nodeTimeTrace base slot ++ notDueTrace base)
    else first ++ second
  else first

def eligibilityState (base now : Word) (node : Peer) (s : Machine) :=
  let t := forPeerState base (node.marker.zeroExtend 64) (presenceState base (node.marker.zeroExtend 64) s)
  if node.marker = 1 then
    let u := isPendingState base (node.pending.zeroExtend 64) (pendingState base (node.pending.zeroExtend 64) t)
    if node.pending = 0 then notDueState base now node.check (nodeTimeState base node.check u)
    else u
  else t

theorem branch_reg (s : Machine) (pc : Word) (r : Register)
    (h : r ≠ .PC) (g : r ≠ .nextPC) :
    (branchState s pc).regs.get? r = s.regs.get? r := by
  unfold branchState
  rw [read_put_other _ _ _ _ h,read_put_other _ _ _ _ g]

theorem eligibility_held (base now : Word) (node : Peer) (s : Machine) :
    Held s (eligibilityState base now node s) := by
  unfold eligibilityState
  dsimp only
  split
  · split
    · constructor
      · rfl
      all_goals simp (disch := decide) only [notDueState,nodeTimeState,isPendingState,pendingState,
        forPeerState,presenceState,branch_reg,advance_other]
    · constructor
      · rfl
      all_goals simp (disch := decide) only [isPendingState,pendingState,forPeerState,presenceState,
        branch_reg,advance_other]
  · constructor
    · rfl
    all_goals simp (disch := decide) only [forPeerState,presenceState,branch_reg,advance_other]

theorem eligible_run {p : Placement} {s : Machine} {base stop : Word} {slot now : Word} (node : Peer)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42))
    (ptr : s.regs.get? .x18 = some slot) (clock : s.regs.get? .x20 = some now)
    (marker : (mappedBytes (view p s) (slot+104) 1).zeroExtend 64 = node.marker.zeroExtend 64)
    (flag : node.marker = 1 → (mappedBytes (view p s) (slot+108) 1).zeroExtend 64 = node.pending.zeroExtend 64)
    (time : node.marker = 1 → node.pending = 0 → mappedBytes (view p s) (slot+128) 8 = node.check)
    (g0 : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (slot+104))
    (g1 : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (slot+108))
    (g2 : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (slot+128)) :
    let t := eligibilityState base now node s
    BodyReplay base stop s (eligibilityTrace base slot node) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base (if node.due now then 49 else 53)) ∧
    Held s t ∧ (node.due now → t.regs.get? .x5 = some node.check) := by
  have saved := eligibility_held base now node s
  obtain ⟨r0,k0⟩ := presence_run region pc ptr g0 marker
  obtain ⟨r1,k1⟩ := forPeer_run (v := node.marker.zeroExtend 64)
    (fun t h e => region t (k0.trans h) e) (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  let t := forPeerState base (node.marker.zeroExtend 64) (presenceState base (node.marker.zeroExtend 64) s)
  have kt := k0.trans k1
  have c1 : t.regs.get? .PC = some (sitePC base (forPeerTarget (node.marker.zeroExtend 64))) := read_put _ _ _
  rw [member_case] at c1
  dsimp only [eligibilityState,eligibilityTrace] at saved ⊢
  by_cases live : node.marker = 1
  case neg =>
    have bad : ¬ node.due now := fun h => live h.1
    rw [if_neg live] at c1 saved
    rw [if_neg live,if_neg live,if_neg bad]
    exact ⟨r0.append r1,kt,c1,saved,fun h => (bad h).elim⟩
  rw [if_pos live] at c1 saved
  rw [if_pos live,if_pos live]
  have ptr' : t.regs.get? .x18 = some slot := by
    dsimp only [t,forPeerState,presenceState]
    rw [branch_reg _ _ _ (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact ptr
  obtain ⟨r2,k2⟩ := pending_run (s := t) (word := node.pending.zeroExtend 64)
    (fun v h e => region v (kt.trans h) e) c1 ptr' (fun v h e => g1 v (kt.trans h) e) (flag live)
  have k := kt.trans k2
  obtain ⟨r3,k3⟩ := isPending_run (answer := node.pending.zeroExtend 64)
    (fun v h e => region v (k.trans h) e) (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  let u := isPendingState base (node.pending.zeroExtend 64) (pendingState base (node.pending.zeroExtend 64) t)
  have ku := k.trans k3
  have c3 : u.regs.get? .PC = some (sitePC base (isPendingTarget (node.pending.zeroExtend 64))) := read_put _ _ _
  rw [pending_case] at c3
  have both := (r0.append r1).append (r2.append r3)
  by_cases idle : node.pending = 0
  case neg =>
    have bad : ¬ node.due now := fun h => idle h.2.1
    rw [if_neg idle] at c3 saved
    rw [if_neg idle,if_neg idle,if_neg bad]
    exact ⟨both,ku,c3,saved,fun h => (bad h).elim⟩
  rw [if_pos idle] at c3 saved
  rw [if_pos idle,if_pos idle]
  have ptr'' : u.regs.get? .x18 = some slot := by
    dsimp only [u,isPendingState,pendingState]
    rw [branch_reg _ _ _ (by decide) (by decide),advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact ptr'
  obtain ⟨r4,k4⟩ := nodeTime_run (s := u) (word := node.check)
    (fun v h e => region v (ku.trans h) e) c3 ptr'' (fun v h e => g2 v (ku.trans h) e) (time live idle)
  have kv := ku.trans k4
  have stamp : (nodeTimeState base node.check u).regs.get? .x20 = some now := by
    dsimp only [nodeTimeState,u,isPendingState,pendingState,t,forPeerState,presenceState]
    repeat' first | rw [branch_reg _ _ _ (by decide) (by decide)] | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact clock
  obtain ⟨r5,k5⟩ := notDue_run (endAt := node.check) (fun v h e => region v (kv.trans h) e)
    (read_put _ _ _) stamp ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have due : node.due now ↔ node.check.toNat ≤ now.toNat :=
    ⟨fun h => h.2.2,fun h => ⟨live,idle,h⟩⟩
  simp only [due,← due_case]
  refine ⟨both.append (r4.append r5),kv.trans k5,read_put _ _ _,saved,fun _ => ?_⟩
  dsimp only [notDueState]
  rw [branch_reg _ _ _ (by decide) (by decide)]
  exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Discv5.Timers.RISCV64
