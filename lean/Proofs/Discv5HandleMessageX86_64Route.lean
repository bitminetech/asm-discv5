import Proofs.Discv5HandleMessageX86_64Segments
import Proofs.Discv5HandleMessage

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

/-- Tie the finite comparison chain to the common message reference. -/
theorem route_choice : ∀ v : BitVec 8, handler ⟨v⟩ =
    (if skipPingJump v then
    (if skipPongJump v then
    (if skipFindNodeJump v then
    (if skipNodesJump v then
    (if skipTalkReqJump v then
      none
    else (some .talkReq))
    else (some .nodes))
    else (some .findNode))
    else (some .pong))
    else (some .ping)) := by
  decide +kernel

def handlerSite : Option Handler → Site
  | (some .ping) => 54
  | (some .pong) => 58
  | (some .findNode) => 62
  | (some .nodes) => 66
  | (some .talkReq) => 70
  | none => 71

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

def routeState (base : Address) (v : BitVec 8) (s : Cpu) (h : Option Handler) :=
  let t0 := handlerArgsState base s
  let t1 := skipPingState base v t0
  let t2 := skipPongState base v t1
  let t3 := skipFindNodeState base v t2
  let t4 := skipNodesState base v t3
  let t5 := skipTalkReqState base v t4
  match h with
  | (some .ping) => t1
  | (some .pong) => t2
  | (some .findNode) => t3
  | (some .nodes) => t4
  | (some .talkReq) => t5
  | none => t5

theorem route_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 51 s) (tag : s.regs.r13 = v.zeroExtend 64)
    (valid : ∀ i, canonical (sitePC initial.rip i) = true) :
    Replay initial.rip (continuation initial) s (routeTrace initial.rip (handler ⟨v⟩))
      (routeState initial.rip v s (handler ⟨v⟩)) ∧
    Cursor initial (handlerSite (handler ⟨v⟩)) (routeState initial.rip v s (handler ⟨v⟩)) := by
  obtain ⟨r0,c0⟩ := handlerArgs_run entry cur
  have choice := route_choice v
  obtain ⟨r1,c1⟩ := skipPing_run entry c0 tag (valid 56)
  unfold skipPingTarget at c1
  cases h1 : skipPingJump v
  · rw [h1,if_neg (by decide)] at c1 choice
    rw [choice]
    exact ⟨r0.append (r1),c1⟩
  rw [h1,if_pos rfl] at c1 choice
  obtain ⟨r2,c2⟩ := skipPong_run entry c1 tag (valid 60)
  unfold skipPongTarget at c2
  cases h2 : skipPongJump v
  · rw [h2,if_neg (by decide)] at c2 choice
    rw [choice]
    exact ⟨r0.append (r1.append (r2)),c2⟩
  rw [h2,if_pos rfl] at c2 choice
  obtain ⟨r3,c3⟩ := skipFindNode_run entry c2 tag (valid 64)
  unfold skipFindNodeTarget at c3
  cases h3 : skipFindNodeJump v
  · rw [h3,if_neg (by decide)] at c3 choice
    rw [choice]
    exact ⟨r0.append (r1.append (r2.append (r3))),c3⟩
  rw [h3,if_pos rfl] at c3 choice
  obtain ⟨r4,c4⟩ := skipNodes_run entry c3 tag (valid 68)
  unfold skipNodesTarget at c4
  cases h4 : skipNodesJump v
  · rw [h4,if_neg (by decide)] at c4 choice
    rw [choice]
    exact ⟨r0.append (r1.append (r2.append (r3.append (r4)))),c4⟩
  rw [h4,if_pos rfl] at c4 choice
  obtain ⟨r5,c5⟩ := skipTalkReq_run entry c4 tag (valid 71)
  unfold skipTalkReqTarget at c5
  cases h5 : skipTalkReqJump v
  · rw [h5,if_neg (by decide)] at c5 choice
    rw [choice]
    exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),c5⟩
  rw [h5,if_pos rfl] at c5 choice
  rw [choice]
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),c5⟩

theorem route_bound (base : Address) (h : Option Handler) :
    (routeTrace base h).length ≤ 11 := by
  cases h with
  | none => exact Nat.le_refl _
  | some h => cases h <;> exact of_decide_eq_true rfl

end Discv5.HandleMessage.X86_64
