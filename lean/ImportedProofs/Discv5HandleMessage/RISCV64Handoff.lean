import ImportedProofs.Discv5HandleMessage.Directory
import ImportedProofs.Discv5HandleMessage.RISCV64Parse

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 360000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode.RISCV64 (fixedRegs)
variable {m : Arm64.Memory} {d : SendMessage.Input} {id : ByteArray}
  {xs : List EthLib.Serialization.Rlp.Item} {b : Directory} {sp : Address}

private theorem handler_frame (base work : Address) (v : BitVec 8) (s : Machine) (h : Handler) :
    let t := invokeState base h (routeState base work v s (some h))
    t.regs.get? .x2 = s.regs.get? .x2 ∧ fixedRegs t = fixedRegs s := by
  cases h <;> refine ⟨?_,Prod.ext ?_ ?_⟩ <;>
    simp (disch := decide) only [fixedRegs,invokeState,called,routeState,skipPingState,
      skipPongState,skipFindNodeState,skipNodesState,skipTalkReqState,handlerArgsState,
      branchState,read_put_other,advance_other]

theorem handoff {h : Handler} (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 75))
    (held : Tagged l tag s)
    (selected : handler tag = some h)
    (data : Stored l (ramView p s) body id xs)
    (prior : Retained l m (ramView p s))
    (v : (childLayout l sp).Valid d) (reply : l.origin = .reply)
    (source : Needs (childLayout l sp) m d b id xs h)
    (aligned : Sail.BitVec.access (childPC base (callee h)) 0 = 0#1) :
    let t := invokeState base h (routeState base l.scratch.base tag.toBitVec s (some h))
    ∃ trace, BodyReplay base stop s trace t ∧ trace.length ≤ 12 ∧
      trace = routeTrace base (some h) ++ invokeTrace base h ∧
      t.regs.get? .x10 = some (l.scratch.base) ∧
      t.regs.get? .PC = some (childPC base (callee h)) ∧
      t.regs.get? .x1 = some (sitePC base (resume h)) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ fixedRegs t = fixedRegs s ∧
      Retained l m (ramView p t) ∧ Stored (childLayout l sp) (ramView p t) body id xs ∧
      Supplied (childLayout l sp) m (ramView p t) d b id xs h := by
  obtain ⟨t,trace,path,bound,exactTrace,state,arg,pc,link,frame,stored⟩ :=
    selected_handler region cur held.work held.label selected data aligned
  have keep : Retained l m (ramView p t) := by
    simp only [ramView,view,frame]
    exact prior
  have ok := supply v reply source (keep.child sp) (stored.child sp)
  subst t
  obtain ⟨stack,fixed⟩ := handler_frame base l.scratch.base tag.toBitVec s h
  exact ⟨trace,path,bound,exactTrace,arg,pc,link,stack,fixed,keep,stored.child sp,ok⟩

end Discv5.HandleMessage.RISCV64
