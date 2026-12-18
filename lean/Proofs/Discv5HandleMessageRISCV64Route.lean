import Proofs.Discv5HandleMessageRISCV64Segments
import Proofs.Discv5HandleMessage

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

/-- Tie the finite comparison chain to the common message reference. -/
theorem route_choice : ∀ v : BitVec 8, handler ⟨v⟩ =
    (if skipPingJump (v.zeroExtend 64) then
    (if skipPongJump (v.zeroExtend 64) then
    (if skipFindNodeJump (v.zeroExtend 64) then
    (if skipNodesJump (v.zeroExtend 64) then
    (if skipTalkReqJump (v.zeroExtend 64) then
      none
    else (some .talkReq))
    else (some .nodes))
    else (some .findNode))
    else (some .pong))
    else (some .ping)) := by
  decide +kernel

def handlerSite : Option Handler → SiteIndex
  | (some .ping) => 78
  | (some .pong) => 82
  | (some .findNode) => 86
  | (some .nodes) => 90
  | (some .talkReq) => 94
  | none => 95

def routeTrace (base : Address) : Option Handler → List Access
  | (some .ping) => handlerArgsTrace base ++
      skipPingTrace base
  | (some .pong) => handlerArgsTrace base ++
      skipPingTrace base ++
      skipPongTrace base
  | (some .findNode) => handlerArgsTrace base ++
      skipPingTrace base ++
      skipPongTrace base ++
      skipFindNodeTrace base
  | (some .nodes) => handlerArgsTrace base ++
      skipPingTrace base ++
      skipPongTrace base ++
      skipFindNodeTrace base ++
      skipNodesTrace base
  | (some .talkReq) => handlerArgsTrace base ++
      skipPingTrace base ++
      skipPongTrace base ++
      skipFindNodeTrace base ++
      skipNodesTrace base ++
      skipTalkReqTrace base
  | none => handlerArgsTrace base ++
      skipPingTrace base ++
      skipPongTrace base ++
      skipFindNodeTrace base ++
      skipNodesTrace base ++
      skipTalkReqTrace base

def routeState (base work : Address) (v : BitVec 8) (s : Machine) (h : Option Handler) :=
  let t0 := handlerArgsState base work s
  let t1 := skipPingState base (v.zeroExtend 64) t0
  let t2 := skipPongState base (v.zeroExtend 64) t1
  let t3 := skipFindNodeState base (v.zeroExtend 64) t2
  let t4 := skipNodesState base (v.zeroExtend 64) t3
  let t5 := skipTalkReqState base (v.zeroExtend 64) t4
  match h with
  | (some .ping) => t1
  | (some .pong) => t2
  | (some .findNode) => t3
  | (some .nodes) => t4
  | (some .talkReq) => t5
  | none => t5

theorem route_run {p : Placement} {s : Machine} {base stop work : Address} {v : BitVec 8}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 75)) (arg : s.regs.get? .x26 = some work)
    (tag : s.regs.get? .x20 = some (v.zeroExtend 64)) :
    BodyReplay base stop s (routeTrace base (handler ⟨v⟩)) (routeState base work v s (handler ⟨v⟩)) ∧
      Kept s (routeState base work v s (handler ⟨v⟩)) ∧
      (routeState base work v s (handler ⟨v⟩)).regs.get? .PC = some (sitePC base (handlerSite (handler ⟨v⟩))) := by
  obtain ⟨r0,k0⟩ := handlerArgs_run region pc arg
  let t0 := handlerArgsState base work s
  have a0 : t0.regs.get? .x20 = some (v.zeroExtend 64) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans tag
  have pc0 : t0.regs.get? .PC = some (sitePC base 76) := read_put _ _ _
  have choice := route_choice v
  let t1 := skipPingState base (v.zeroExtend 64) t0
  obtain ⟨r1,step1⟩ := skipPing_run (p := p) (stop := stop) (s := t0)
    (fun u k m => region u (k0.trans k) m) pc0 a0
  have k1 : Kept s t1 := k0.trans step1
  have pc1 : t1.regs.get? .PC = some (sitePC base (skipPingTarget (v.zeroExtend 64))) := read_put _ _ _
  unfold skipPingTarget at pc1
  cases h1 : skipPingJump (v.zeroExtend 64)
  · rw [h1,if_neg (by decide)] at pc1 choice
    rw [choice]
    exact ⟨r0.append (r1),k1,pc1⟩
  rw [h1,if_pos rfl] at pc1 choice
  have a1 : t1.regs.get? .x20 = some (v.zeroExtend 64) := by
    unfold t1 skipPingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans a0
  let t2 := skipPongState base (v.zeroExtend 64) t1
  obtain ⟨r2,step2⟩ := skipPong_run (p := p) (stop := stop) (s := t1)
    (fun u k m => region u (k1.trans k) m) pc1 a1
  have k2 : Kept s t2 := k1.trans step2
  have pc2 : t2.regs.get? .PC = some (sitePC base (skipPongTarget (v.zeroExtend 64))) := read_put _ _ _
  unfold skipPongTarget at pc2
  cases h2 : skipPongJump (v.zeroExtend 64)
  · rw [h2,if_neg (by decide)] at pc2 choice
    rw [choice]
    exact ⟨r0.append (r1.append (r2)),k2,pc2⟩
  rw [h2,if_pos rfl] at pc2 choice
  have a2 : t2.regs.get? .x20 = some (v.zeroExtend 64) := by
    unfold t2 skipPongState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans a1
  let t3 := skipFindNodeState base (v.zeroExtend 64) t2
  obtain ⟨r3,step3⟩ := skipFindNode_run (p := p) (stop := stop) (s := t2)
    (fun u k m => region u (k2.trans k) m) pc2 a2
  have k3 : Kept s t3 := k2.trans step3
  have pc3 : t3.regs.get? .PC = some (sitePC base (skipFindNodeTarget (v.zeroExtend 64))) := read_put _ _ _
  unfold skipFindNodeTarget at pc3
  cases h3 : skipFindNodeJump (v.zeroExtend 64)
  · rw [h3,if_neg (by decide)] at pc3 choice
    rw [choice]
    exact ⟨r0.append (r1.append (r2.append (r3))),k3,pc3⟩
  rw [h3,if_pos rfl] at pc3 choice
  have a3 : t3.regs.get? .x20 = some (v.zeroExtend 64) := by
    unfold t3 skipFindNodeState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans a2
  let t4 := skipNodesState base (v.zeroExtend 64) t3
  obtain ⟨r4,step4⟩ := skipNodes_run (p := p) (stop := stop) (s := t3)
    (fun u k m => region u (k3.trans k) m) pc3 a3
  have k4 : Kept s t4 := k3.trans step4
  have pc4 : t4.regs.get? .PC = some (sitePC base (skipNodesTarget (v.zeroExtend 64))) := read_put _ _ _
  unfold skipNodesTarget at pc4
  cases h4 : skipNodesJump (v.zeroExtend 64)
  · rw [h4,if_neg (by decide)] at pc4 choice
    rw [choice]
    exact ⟨r0.append (r1.append (r2.append (r3.append (r4)))),k4,pc4⟩
  rw [h4,if_pos rfl] at pc4 choice
  have a4 : t4.regs.get? .x20 = some (v.zeroExtend 64) := by
    unfold t4 skipNodesState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans a3
  let t5 := skipTalkReqState base (v.zeroExtend 64) t4
  obtain ⟨r5,step5⟩ := skipTalkReq_run (p := p) (stop := stop) (s := t4)
    (fun u k m => region u (k4.trans k) m) pc4 a4
  have k5 : Kept s t5 := k4.trans step5
  have pc5 : t5.regs.get? .PC = some (sitePC base (skipTalkReqTarget (v.zeroExtend 64))) := read_put _ _ _
  unfold skipTalkReqTarget at pc5
  cases h5 : skipTalkReqJump (v.zeroExtend 64)
  · rw [h5,if_neg (by decide)] at pc5 choice
    rw [choice]
    exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),k5,pc5⟩
  rw [h5,if_pos rfl] at pc5 choice
  rw [choice]
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),k5,pc5⟩

theorem route_bound (base : Address) (h : Option Handler) :
    (routeTrace base h).length ≤ 11 := by
  cases h with
  | none => exact Nat.le_refl _
  | some h => cases h <;> exact of_decide_eq_true rfl

end Discv5.HandleMessage.RISCV64
