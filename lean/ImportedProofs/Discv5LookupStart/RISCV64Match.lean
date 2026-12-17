import ImportedProofs.Discv5LookupStart.RISCV64Comparable
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i book' d' code other}

theorem public_count (loans : Loans p l k n s) (data : Scanned l i book d (reserve l code) k n (ramView p s)) :
    CandidateInsert.RISCV64.count p s s = (seededPrefix i n).length := by
  have small := (seededPrefix_seeded i n).1
  have eq := data.entries.size
  change (ramView p s).read64 ((lookupArea l k).base+48#64) = _ at eq
  rw [CandidateInsert.RISCV64.count,CandidateInsert.RISCV64.countAddress,loans.loc,← view_word,eq,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem insert_public (_same : Comparable c c') (small : n < NodeFind.slotCount)
    (hit : (i.nodes n).marker = 1)
    (h : Handoff p l code s u (childPC base .candidate_insert) (sitePC base 52)) (h' : Handoff p l code s' u' (childPC base .candidate_insert) (sitePC base 52))
    (a1 : Loans p l k n u) (a2 : Loans p l k n u')
    (left : Scanned l i book d (reserve l code) k n (ramView p u)) (right : Scanned l i book' d' (reserve l code) k n (ramView p u')) :
    CandidateInsert.RISCV64.SamePublic p p u u' := by
  refine ⟨(h.back.trans h'.back.symm), (by rw [CandidateInsert.RISCV64.stackPointer,CandidateInsert.RISCV64.stackPointer,h.sp,h'.sp]),
    (by rw [CandidateInsert.RISCV64.context,CandidateInsert.RISCV64.context,a1.work,a2.work]),a1.identity.trans a2.identity.symm,a1.loc.trans a2.loc.symm,a1.node.trans a2.node.symm,
    ?_,?_,?_,(public_count a1 left).trans (public_count a2 right).symm,?_⟩
  · rw [id_read,id_read,a1.identity,a2.identity,unique_id left.table.localId,unique_id right.table.localId]
  · rw [id_read,id_read,a1.loc,a2.loc,unique_id left.target,unique_id right.target]
  · rw [id_read,id_read,a1.node,a2.node,unique_id (left.table.member n small hit).1.id,
      unique_id (right.table.member n small hit).1.id]
  · intro j hj
    rw [public_count a1 left] at hj
    have member := List.getElem?_eq_getElem hj
    have one := (left.entries.slots j _ member).1.id
    have two := (right.entries.slots j _ member).1.id
    rw [id_read,id_read,CandidateInsert.RISCV64.slot,CandidateInsert.RISCV64.slot,a1.loc,a2.loc]
    exact (unique_id one).trans (unique_id two).symm
end Discv5.LookupStart.RISCV64
