import ImportedProofs.Discv5HandleMessage.Directory
import ImportedProofs.Discv5HandleMessage.ARM64Parse

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 360000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode.ARM64 (fixedRegs)
variable {m : Arm64.Memory} {d : SendMessage.Input} {id : ByteArray}
  {xs : List EthLib.Serialization.Rlp.Item} {b : Directory} {sp : Address}

private theorem handler_frame (base : Address) (v : BitVec 8) (s : State) (h : Handler) :
    let t := invokeState base h (routeState base v s (some h))
    t.sp = s.sp ∧ fixedRegs t = fixedRegs s ∧ t.status = s.status := by
  cases h <;> exact ⟨rfl,rfl,rfl⟩

theorem handoff {h : Handler} (entry : SaveEntry initial) (cur : Cursor initial 62 s)
    (held : Tagged l tag s)
    (selected : handler tag = some h)
    (data : Stored l s.mem body id xs)
    (prior : Retained l m s.mem)
    (v : (childLayout l sp).Valid d) (reply : l.origin = .reply)
    (source : Needs (childLayout l sp) m d b id xs h) :
    let t := invokeState initial.pc h (routeState initial.pc tag.toBitVec s (some h))
    ∃ trace, Replay initial.pc (continuation initial) s trace t ∧ trace.length ≤ 12 ∧
      trace = routeTrace initial.pc (some h) ++ invokeTrace initial.pc h ∧
      t.readReg64 (.gpr 0) = l.scratch.base ∧
      t.pc = childPC initial.pc (callee h) ∧ t.readReg64 .lr = sitePC initial.pc (resume h) ∧
      t.sp = s.sp ∧ fixedRegs t = fixedRegs s ∧
      t.status = .Running ∧
      Retained l m t.mem ∧ Stored (childLayout l sp) t.mem body id xs ∧
      Supplied (childLayout l sp) m t.mem d b id xs h := by
  obtain ⟨t,trace,path,bound,exactTrace,state,arg,pc,link,frame,stored⟩ :=
    selected_handler entry cur held.label held.work selected data
  have keep : Retained l m t.mem := by
    rw [frame]
    exact prior
  have ok := supply v reply source (keep.child sp) (stored.child sp)
  subst t
  obtain ⟨stack,fixed,live⟩ := handler_frame initial.pc tag.toBitVec s h
  exact ⟨trace,path,bound,exactTrace,arg,pc,link,stack,fixed,live.trans cur.live,keep,stored.child sp,ok⟩

end Discv5.HandleMessage.ARM64
