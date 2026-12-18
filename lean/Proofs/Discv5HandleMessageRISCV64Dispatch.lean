import Proofs.Discv5HandleMessageRISCV64Route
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

def callee : Handler → Child
  | .ping => .on_ping
  | .pong => .on_pong
  | .findNode => .on_findnode
  | .nodes => .on_nodes
  | .talkReq => .on_talkreq

def resume : Handler → SiteIndex
  | .ping => 79
  | .pong => 83
  | .findNode => 87
  | .nodes => 91
  | .talkReq => 95

def invokeTrace (base : Address) (h : Handler) : List Access :=
  [mark base (handlerSite (some h))]

def invokeState (base : Address) (h : Handler) (t : Machine) :=
  called t (childPC base (callee h)) (sitePC base (resume h))

theorem invoke_run {p : Placement} {s : Machine} {base stop : Address} (h : Handler)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base (handlerSite (some h))))
    (aligned : Sail.BitVec.access (childPC base (callee h)) 0 = 0#1) :
    BodyReplay base stop s (invokeTrace base h)
      (invokeState base h s) := by
  cases h
  · exact on_ping_jump region pc aligned
  · exact on_pong_jump region pc aligned
  · exact on_findnode_jump region pc aligned
  · exact on_nodes_jump region pc aligned
  · exact on_talkreq_jump region pc aligned

def joinTrace (base : Address) : Handler → List Access
  | .ping => [mark base 79]
  | .pong => [mark base 83]
  | .findNode => [mark base 87]
  | .nodes => [mark base 91]
  | .talkReq => []

def joinState (base : Address) (s : Machine) : Handler → Machine
  | .talkReq => s
  | _ => branchState s (sitePC base 95)

theorem join_run {p : Placement} {s : Machine} {base stop : Address} (h : Handler)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base (resume h))) :
    BodyReplay base stop s (joinTrace base h) (joinState base s h) ∧
      Kept s (joinState base s h) := by
  cases h
  · have zca := (region _ (kept_put (.refl s) .nextPC (fallPC base 79) rfl) rfl).compressed
    exact ⟨jumpAt (region s (.refl s) rfl) 79 95 pc 48 rfl rfl zca,
      kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  · have zca := (region _ (kept_put (.refl s) .nextPC (fallPC base 83) rfl) rfl).compressed
    exact ⟨jumpAt (region s (.refl s) rfl) 83 95 pc 36 rfl rfl zca,
      kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  · have zca := (region _ (kept_put (.refl s) .nextPC (fallPC base 87) rfl) rfl).compressed
    exact ⟨jumpAt (region s (.refl s) rfl) 87 95 pc 24 rfl rfl zca,
      kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  · have zca := (region _ (kept_put (.refl s) .nextPC (fallPC base 91) rfl) rfl).compressed
    exact ⟨jumpAt (region s (.refl s) rfl) 91 95 pc 12 rfl rfl zca,
      kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  · exact ⟨.done s,.refl s⟩

theorem join_bound (base : Address) (h : Handler) : (joinTrace base h).length ≤ 1 := by
  cases h <;> exact of_decide_eq_true rfl

theorem invoke_argument (base work : Address) (v : BitVec 8) (h : Handler) (s : Machine) :
    let t := invokeState base h (routeState base work v s (some h))
    t.regs.get? .x10 = some work ∧ t.mem = s.mem ∧
      t.regs.get? .x1 = some (sitePC base (resume h)) ∧
      t.regs.get? .PC = some (childPC base (callee h)) := by
  dsimp only
  refine ⟨?_,?_,?_,read_put _ _ _⟩
  · have pass (t : Machine) (pc next : Address) (n : Address) :
        (branchState (advanceData t pc .x17 n) next).regs.get? .x10 = t.regs.get? .x10 := by
      unfold branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
      exact advance_other _ _ _ _ _ (by decide) (by decide) (by decide)
    unfold invokeState called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    cases h <;> simp only [routeState,skipPingState,skipPongState,skipFindNodeState,
      skipNodesState,skipTalkReqState,pass,handlerArgsState] <;>
      exact advance_here _ _ _ _ (by decide)
  · cases h <;> rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Discv5.HandleMessage.RISCV64
