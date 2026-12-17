import ImportedProofs.Discv5OnNodes.RISCV64MatchEntry
noncomputable section

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

theorem match_return {u : Machine} {ys} (entry : RequestMatch.RISCV64.Entry p u (childPC base .request_match))
    (run : RequestMatch.RISCV64.Completed (childPC base .request_match) u t ys) : Returned u t := by
  have abi := RISCV64.discv5_request_match.equal.abi p u t (childPC base .request_match) ys entry run
  obtain ⟨pc,sp,saved,keep⟩ := abi
  exact ⟨pc,sp,saved,Prod.ext (keep.registers .x3 rfl) (keep.registers .x4 rfl)⟩

theorem match_frame {u : Machine} {ys} (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .request_match) (sitePC base 41))
    (entry : RequestMatch.RISCV64.Entry p u (childPC base .request_match))
    (run : RequestMatch.RISCV64.Completed (childPC base .request_match) u t ys) :
    Setup l code (ramView p u) (ramView p t) := by
  have frame := (RISCV64.discv5_request_match.equal.memorySafety p u t (childPC base .request_match) ys entry run).2
  intro q hit
  have area : Reply.footprint l (reserve l code) q :=
    hit.elim (fun z => .inl (.inl (.inl z))) (fun z => (o.retire.data z).1)
  have outside : ¬ RequestMatch.RISCV64.OwnedPhysical p u (p.physical q) := by
    rintro ⟨z,owned,same⟩
    have below := call.find_stack o owned
    have loc := o.linear.unique _ _ area (below.area o.envelope o.retire) same
    subst z
    exact below.separate o.envelope o.retire hit
  exact congrArg (fun v => Option.getD v 0) (frame _ outside)

theorem match_post {u : Machine} {ys} (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .request_match) (sitePC base 41))
    (arg : MatchArgs l i u)
    (data : Supplied l i d (ramView p u))
    (entry : RequestMatch.RISCV64.Entry p u (childPC base .request_match))
    (run : RequestMatch.RISCV64.Completed (childPC base .request_match) u t ys) :
    Pinned p base l code initial (sitePC base 41) t ∧
      t.regs.get? .x10 = some (requestAddress l i) ∧
      Unchanged l (ramView p s) (ramView p t) := by
  have value := RISCV64.discv5_request_match.equal.reference p u t (childPC base .request_match) ys entry run
  have frame := match_frame o call entry run
  have done := call.resume (match_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done,?_,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  rw [RequestMatch.RISCV64.resultAddress,arg.result data,arg.table data] at value
  have slots : RequestMatch.RISCV64.slotAddress (l.state+233136) =
      (fun j => (record l j).base) := by
    funext k
    exact offset_record l k
  rw [slots] at value
  exact value

end Discv5.OnNodes.RISCV64
