import ImportedProofs.Discv5HandleMessage.Handlers
import ImportedProofs.Discv5HandleMessage.RISCV64LookupPost

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

variable {d : SendMessage.Input} {id : ByteArray} {xs : List EthLib.Serialization.Rlp.Item}

theorem unsupported (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 75))
    (work : s.regs.get? .x26 = some l.scratch.base) (label : s.regs.get? .x20 = some (tag.toBitVec.zeroExtend 64))
    (selected : handler tag = none) :
    ∃ t trace, BodyReplay base stop s trace t ∧ trace.length ≤ 11 ∧
      trace = routeTrace base none ∧
      t = routeState base l.scratch.base tag.toBitVec s none ∧
      Kept s t ∧ t.mem = s.mem ∧ t.regs.get? .PC = some (sitePC base 95) := by
  obtain ⟨route,k,pc⟩ := route_run (v := tag.toBitVec) region cur work label
  change handler ⟨tag.toBitVec⟩ = _ at selected
  rw [selected] at route k pc
  exact ⟨_,_,route,route_bound _ _,rfl,rfl,k,rfl,pc⟩

theorem selected_handler {h : Handler} (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 75))
    (work : s.regs.get? .x26 = some l.scratch.base) (label : s.regs.get? .x20 = some (tag.toBitVec.zeroExtend 64))
    (selected : handler tag = some h)
    (data : Stored l (ramView p s) body id xs)
    (aligned : Sail.BitVec.access (childPC base (callee h)) 0 = 0#1) :
    ∃ t trace, BodyReplay base stop s trace t ∧ trace.length ≤ 12 ∧
      trace = routeTrace base (some h) ++ invokeTrace base h ∧
      t = invokeState base h (routeState base l.scratch.base tag.toBitVec s (some h)) ∧
      t.regs.get? .x10 = some l.scratch.base ∧
      t.regs.get? .PC = some (childPC base (callee h)) ∧
      t.regs.get? .x1 = some (sitePC base (resume h)) ∧ t.mem = s.mem ∧
      Stored l (ramView p t) body id xs := by
  obtain ⟨route,k,pc⟩ := route_run (v := tag.toBitVec) region cur work label
  change handler ⟨tag.toBitVec⟩ = _ at selected
  rw [selected] at route k pc
  let u := routeState base l.scratch.base tag.toBitVec s (some h)
  have frame : u.mem = s.mem := by cases h <;> rfl
  have reg : RegionReady p u base stop := fun t kh e => region t (k.trans kh) (e.trans frame)
  have call := invoke_run h reg pc aligned
  obtain ⟨src,frameOut,back,loc⟩ := invoke_argument base l.scratch.base tag.toBitVec h s
  have bound := route_bound base (some h)
  refine ⟨_,_,route.append call,?_,rfl,rfl,src,loc,back,frameOut,?_⟩
  · rw [List.length_append]
    change _ + 1 ≤ 12
    omega
  · have eq : ramView p (invokeState base h u) = ramView p s := by
      change (invokeState base h u).mem = s.mem at frameOut
      simp only [ramView,view,frameOut]
    rw [eq]; exact data

end Discv5.HandleMessage.RISCV64
