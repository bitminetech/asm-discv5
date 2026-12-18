import ImportedProofs.Discv5HandleMessage.Handlers
import ImportedProofs.Discv5HandleMessage.ARM64LookupPost

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

variable {d : SendMessage.Input} {id : ByteArray} {xs : List EthLib.Serialization.Rlp.Item}

theorem unsupported (entry : SaveEntry initial) (cur : Cursor initial 62 s)
    (label : s.readReg64 (.gpr 22) = tag.toBitVec.zeroExtend 64)
    (selected : handler tag = none) :
    ∃ t trace, Replay initial.pc (continuation initial) s trace t ∧ trace.length ≤ 11 ∧
      trace = routeTrace initial.pc none ∧
      t = routeState initial.pc tag.toBitVec s none ∧
      t.mem = s.mem ∧ Cursor initial 82 t := by
  obtain ⟨route,pc⟩ := route_run (v := tag.toBitVec) entry cur label
  change handler ⟨tag.toBitVec⟩ = _ at selected
  rw [selected] at route pc
  exact ⟨_,_,route,route_bound _ _,rfl,rfl,rfl,pc⟩

theorem selected_handler {h : Handler} (entry : SaveEntry initial) (cur : Cursor initial 62 s)
    (label : s.readReg64 (.gpr 22) = tag.toBitVec.zeroExtend 64)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (selected : handler tag = some h)
    (data : Stored l s.mem body id xs) :
    ∃ t trace, Replay initial.pc (continuation initial) s trace t ∧ trace.length ≤ 12 ∧
      trace = routeTrace initial.pc (some h) ++ invokeTrace initial.pc h ∧
      t = invokeState initial.pc h (routeState initial.pc tag.toBitVec s (some h)) ∧
      t.readReg64 (.gpr 0) = l.scratch.base ∧
      t.pc = childPC initial.pc (callee h) ∧ t.readReg64 .lr = sitePC initial.pc (resume h) ∧ t.mem = s.mem ∧
      Stored l t.mem body id xs := by
  obtain ⟨route,pc⟩ := route_run (v := tag.toBitVec) entry cur label
  change handler ⟨tag.toBitVec⟩ = _ at selected
  rw [selected] at route pc
  let u := routeState initial.pc tag.toBitVec s (some h)
  have call := invoke_run h entry pc
  obtain ⟨src,frame,back,loc⟩ := invoke_argument initial.pc tag.toBitVec h s
  have bound := route_bound initial.pc (some h)
  refine ⟨_,_,route.append call,?_,rfl,rfl,src.trans work,loc,back,frame,?_⟩
  · rw [List.length_append]
    change _ + 1 ≤ 12
    omega
  · rw [frame]; exact data

end Discv5.HandleMessage.ARM64
