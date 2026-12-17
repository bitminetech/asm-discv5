import ImportedProofs.Discv5RequestEnd.RISCV64Resume
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem find_frame {u : Machine} {ys} (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .node_find) (sitePC base 24))
    (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
    (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) :
    LookupStart.Setup l code (ramView p u) (ramView p t) := by
  have frame := (RISCV64.discv5_node_find.equal.memorySafety p u t (childPC base .node_find) ys entry run).2
  intro q hit
  have area : Reply.footprint l (reserve l code) q :=
    hit.elim (fun z => .inl (.inl z)) (fun z => (o.space.data z).1)
  have outside : ¬ NodeFind.RISCV64.OwnedPhysical p u (p.physical q) := by
    rintro ⟨z,owned,same⟩
    have below := call.find_stack o owned
    have loc := o.linear.unique _ _ area (below.area o.envelope o.space) same
    subst z
    exact below.separate o.envelope o.space hit
  exact congrArg (fun v => Option.getD v 0) (frame _ outside)

theorem find_post {u : Machine} {ys} {r : Fin 32} (o : Start p base l i book d code initial)
    (parent : Pinned p base l code initial (sitePC base 21) s)
    (call : Handoff p l code s u (childPC base .node_find) (sitePC base 24))
    (arg : FindArgs l initial u)
    (data : Released l i book d code r (ramView p s))
    (purpose : i.purpose = 2)
    (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
    (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) :
    Pinned p base l code initial (sitePC base 24) t ∧
      t.regs.get? .x10 = some (nodeResult i) ∧
      Released l i book d code r (ramView p t) ∧
      LookupAdvance.Unchanged l (ramView p s) (ramView p t) := by
  have before := data.keep call.setup.same
  have value := RISCV64.discv5_node_find.equal.reference p u t (childPC base .node_find) ys entry run
  have frame := find_frame o call entry run
  have done := call.resume (find_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done.pins parent,?_,before.keep frame.same,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  rw [NodeFind.RISCV64.resultAddress,arg.result o before purpose,arg.table before] at value
  unfold nodeResult
  cases hit : peer i <;> rw [hit] at value
  case none => exact value
  case some j =>
    change t.regs.get? .x10 = some (NodeFind.RISCV64.slotAddress i.nodes j) at value
    rw [NodeFind.RISCV64.slotAddress,Nat.mul_comm] at value
    exact value

theorem search_frame {u : Machine} {ys} (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .candidate_find) (sitePC base 60))
    (entry : CandidateFind.RISCV64.Entry p u (childPC base .candidate_find))
    (run : CandidateFind.RISCV64.Completed (childPC base .candidate_find) u t ys) :
    LookupStart.Setup l code (ramView p u) (ramView p t) := by
  have frame := (RISCV64.discv5_candidate_find.equal.memorySafety p u (childPC base .candidate_find) t ys entry run).2
  intro q hit
  have area : Reply.footprint l (reserve l code) q :=
    hit.elim (fun z => .inl (.inl z)) (fun z => (o.space.data z).1)
  have outside : ¬ CandidateFind.RISCV64.OwnsSpill p u (p.physical q) := by
    rintro ⟨z,owned,same⟩
    have below := call.search_stack o owned
    have loc := o.linear.unique _ _ area (below.area o.envelope o.space) same
    subst z
    exact below.separate o.envelope o.space hit
  exact congrArg (fun v => Option.getD v 0) (frame _ outside)

theorem search_post {u : Machine} {ys} {r : Fin 32} (o : Start p base l i book d code initial)
    (parent : Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base 57) s)
    (call : Handoff p l code s u (childPC base .candidate_find) (sitePC base 60))
    (arg : SearchArgs l i.lookup.lookup initial u)
    (data : Released l i book d code r (ramView p s))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (entry : CandidateFind.RISCV64.Entry p u (childPC base .candidate_find))
    (run : CandidateFind.RISCV64.Completed (childPC base .candidate_find) u t ys) :
    Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base 60) t ∧
      t.regs.get? .x10 = some (searchResult i) ∧
      Released l i book d code r (ramView p t) ∧
      LookupAdvance.Unchanged l (ramView p s) (ramView p t) := by
  have before := data.keep call.setup.same
  have value := RISCV64.discv5_candidate_find.equal.reference p u (childPC base .candidate_find) t ys entry run
  have frame := search_frame o call entry run
  have done := call.resume (search_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done.located parent,?_,before.keep frame.same,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  unfold CandidateFind.RISCV64.Returned at value
  rw [arg.result o before purpose active] at value
  exact value

end Discv5.RequestEnd.RISCV64
