import ImportedProofs.Discv5LookupStart.ARM64Comparable
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i book' d' code other}

theorem public_count (loans : Loans l k n s) (data : Scanned l i book d (reserve l code) k n s.mem) :
    CandidateInsert.ARM64.count s = (seededPrefix i n).length := by
  have small := (seededPrefix_seeded i n).1
  have eq := data.entries.size
  change s.mem.read64 ((lookupArea l k).base+48#64) = _ at eq
  rw [CandidateInsert.ARM64.count,CandidateInsert.ARM64.countAddress,loans.loc,eq,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem insert_public (same : Comparable c c') (small : n < NodeFind.slotCount)
    (hit : (i.nodes n).marker = 1)
    (h : Handoff l code s u (childPC initial.pc .candidate_insert) (sitePC initial.pc 45)) (h' : Handoff l code s' u' (childPC other.pc .candidate_insert) (sitePC other.pc 45))
    (a1 : Loans l k n u) (a2 : Loans l k n u')
    (left : Scanned l i book d (reserve l code) k n u.mem) (right : Scanned l i book' d' (reserve l code) k n u'.mem) :
    CandidateInsert.ARM64.SamePublic u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .candidate_insert)) same.start).trans h'.pc.symm)),
    h.sp.trans h'.sp.symm,(h.back.trans ((congrArg (fun z => (sitePC z 45)) same.start).trans h'.back.symm)),
    a1.work.trans a2.work.symm,a1.loc.trans a2.loc.symm,a1.node.trans a2.node.symm,a1.identity.trans a2.identity.symm,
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
    rw [id_read,id_read,CandidateInsert.ARM64.slot,CandidateInsert.ARM64.slot,a1.loc,a2.loc]
    exact (unique_id one).trans (unique_id two).symm
end Discv5.LookupStart.ARM64
