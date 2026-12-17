import ImportedProofs.Discv5LookupStart.X86_64Comparable
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i book' d' code other}

theorem public_count (loans : Loans l k n s) (data : Scanned l i book d (reserve l code) k n (byteView s.mem)) :
    CandidateInsert.X86_64.count s = (seededPrefix i n).length := by
  have small := (seededPrefix_seeded i n).1
  have eq := data.entries.size
  change (byteView s.mem).read64 ((lookupArea l k).base+48#64) = _ at eq
  rw [CandidateInsert.X86_64.count,CandidateInsert.X86_64.countAddress,loans.loc,byteView_read64,eq,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem insert_public (same : Comparable c c') (small : n < NodeFind.slotCount)
    (hit : (i.nodes n).marker = 1)
    (h : Handoff l code s u (childPC initial.rip .candidate_insert) (sitePC initial.rip 39)) (h' : Handoff l code s' u' (childPC other.rip .candidate_insert) (sitePC other.rip 39))
    (a1 : Loans l k n u) (a2 : Loans l k n u')
    (left : Scanned l i book d (reserve l code) k n (byteView u.mem)) (right : Scanned l i book' d' (reserve l code) k n (byteView u'.mem)) :
    CandidateInsert.X86_64.SamePublic u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .candidate_insert)) same.start).trans h'.pc.symm)),
    h.sp.trans h'.sp.symm,(h.back.trans ((congrArg (fun z => (sitePC z 39)) same.start).trans h'.back.symm)),
    a1.work.trans a2.work.symm,a1.identity.trans a2.identity.symm,a1.loc.trans a2.loc.symm,a1.node.trans a2.node.symm,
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
    rw [id_read,id_read,CandidateInsert.X86_64.slot,CandidateInsert.X86_64.slot,a1.loc,a2.loc]
    exact (unique_id one).trans (unique_id two).symm
end Discv5.LookupStart.X86_64
