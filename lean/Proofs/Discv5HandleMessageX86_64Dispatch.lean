import Proofs.Discv5HandleMessageX86_64Route
import Proofs.Discv5HandleMessage

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

def callee : Handler → Child
  | .ping => .on_ping
  | .pong => .on_pong
  | .findNode => .on_findnode
  | .nodes => .on_nodes
  | .talkReq => .on_talkreq

def resume : Handler → Site
  | .ping => 55
  | .pong => 59
  | .findNode => 63
  | .nodes => 67
  | .talkReq => 71

def invokeTrace (base sp : Address) (h : Handler) : List Access :=
  [⟨sitePC base (handlerSite (some h)),5,none,some (sp-8,8)⟩]

def invokeState (base : Address) (h : Handler) (t : Cpu) :=
  (t.push .q (sitePC base (resume h))).setRip (childPC base (callee h))

theorem invoke_run {initial s : Cpu} (h : Handler)
    (entry : SaveEntry initial)
    (cur : Cursor initial (handlerSite (some h)) s)
    (valid : canonical (childPC initial.rip (callee h)) = true) :
    Replay initial.rip (continuation initial) s (invokeTrace initial.rip s.regs.rsp h)
      (invokeState initial.rip h s) := by
  cases h
  · exact on_ping_jump entry cur valid
  · exact on_pong_jump entry cur valid
  · exact on_findnode_jump entry cur valid
  · exact on_nodes_jump entry cur valid
  · exact on_talkreq_jump entry cur valid

def joinTrace (base : Address) : Handler → List Access
  | .ping => [event base 55]
  | .pong => [event base 59]
  | .findNode => [event base 63]
  | .nodes => [event base 67]
  | .talkReq => []

def joinState (base : Address) (s : Cpu) : Handler → Cpu
  | .talkReq => s
  | _ => s.setRip (sitePC base 71)

theorem join_run {initial s : Cpu} (h : Handler)
    (entry : SaveEntry initial)
    (cur : Cursor initial (resume h) s)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (joinTrace initial.rip h) (joinState initial.rip s h) ∧
      Cursor initial 71 (joinState initial.rip s h) := by
  cases h
  · exact Cursor.jumpAt (i := 55) (j := 71) entry cur 2 50 rfl rfl valid
  · exact Cursor.jumpAt (i := 59) (j := 71) entry cur 2 37 rfl rfl valid
  · exact Cursor.jumpAt (i := 63) (j := 71) entry cur 2 24 rfl rfl valid
  · exact Cursor.jumpAt (i := 67) (j := 71) entry cur 2 11 rfl rfl valid
  · exact ⟨.done s,cur⟩

theorem join_bound (base : Address) (h : Handler) : (joinTrace base h).length ≤ 1 := by
  cases h <;> exact of_decide_eq_true rfl

theorem invoke_argument (base : Address) (v : BitVec 8) (h : Handler) (s : Cpu) :
    let t := invokeState base h (routeState base v s (some h))
    t.regs.rdi = s.regs.r15 ∧ t.regs.rsp = s.regs.rsp - 8#64 ∧
      t.rip = childPC base (callee h) := by
  cases h <;> exact ⟨rfl,rfl,rfl⟩

end Discv5.HandleMessage.X86_64
