import Proofs.Discv5HandleMessageARM64Route
import Proofs.Discv5HandleMessage

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

def callee : Handler → Child
  | .ping => .on_ping
  | .pong => .on_pong
  | .findNode => .on_findnode
  | .nodes => .on_nodes
  | .talkReq => .on_talkreq

def resume : Handler → Site
  | .ping => 66
  | .pong => 70
  | .findNode => 74
  | .nodes => 78
  | .talkReq => 82

def invokeTrace (base : Address) (h : Handler) : List Access :=
  [mark base (handlerSite (some h))]

def invokeState (base : Address) (h : Handler) (t : State) :=
  (t.writeReg64 .lr (sitePC base (resume h))).setPC (childPC base (callee h))

theorem invoke_run {initial s : State} (h : Handler)
    (entry : SaveEntry initial)
    (cur : Cursor initial (handlerSite (some h)) s) :
    Replay initial.pc (continuation initial) s (invokeTrace initial.pc h)
      (invokeState initial.pc h s) := by
  cases h
  · exact on_ping_jump entry cur
  · exact on_pong_jump entry cur
  · exact on_findnode_jump entry cur
  · exact on_nodes_jump entry cur
  · exact on_talkreq_jump entry cur

def joinTrace (base : Address) : Handler → List Access
  | .ping => [mark base 66]
  | .pong => [mark base 70]
  | .findNode => [mark base 74]
  | .nodes => [mark base 78]
  | .talkReq => []

def joinState (base : Address) (s : State) : Handler → State
  | .talkReq => s
  | _ => s.setPC (sitePC base 82)

theorem join_run {initial s : State} (h : Handler)
    (entry : SaveEntry initial)
    (cur : Cursor initial (resume h) s) :
    Replay initial.pc (continuation initial) s (joinTrace initial.pc h) (joinState initial.pc s h) ∧
      Cursor initial 82 (joinState initial.pc s h) := by
  cases h
  · exact Cursor.jumpAt (i := 66) (j := 82) entry cur 64 rfl rfl
  · exact Cursor.jumpAt (i := 70) (j := 82) entry cur 48 rfl rfl
  · exact Cursor.jumpAt (i := 74) (j := 82) entry cur 32 rfl rfl
  · exact Cursor.jumpAt (i := 78) (j := 82) entry cur 16 rfl rfl
  · exact ⟨.done s,cur⟩

theorem join_bound (base : Address) (h : Handler) : (joinTrace base h).length ≤ 1 := by
  cases h <;> exact of_decide_eq_true rfl

theorem invoke_argument (base : Address) (v : BitVec 8) (h : Handler) (s : State) :
    let t := invokeState base h (routeState base v s (some h))
    t.readReg64 (.gpr 0) = s.readReg64 (.gpr 28) ∧ t.mem = s.mem ∧
      t.readReg64 .lr = sitePC base (resume h) ∧ t.pc = childPC base (callee h) := by
  cases h <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Discv5.HandleMessage.ARM64
