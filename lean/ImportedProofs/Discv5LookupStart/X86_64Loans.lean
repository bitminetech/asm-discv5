import ImportedProofs.Discv5LookupStart.X86_64Bounds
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

structure Loans (l : Layout) (k : Fin 4) (n : Nat) (s : Cpu) : Prop where
  work : CandidateInsert.X86_64.scratch s = l.scratch.base
  loc : CandidateInsert.X86_64.lookup s = (lookupArea l k).base
  node : CandidateInsert.X86_64.node s = (memberArea l n).base
  state : CandidateInsert.X86_64.statePtr s = l.state
  identity : CandidateInsert.X86_64.localId s = l.state+72
  bound : CandidateInsert.X86_64.count s ≤ 16
  context : CandidateInsert.X86_64.contextLoan s = ⟨l.scratch.base+8,8⟩
  sourceId : CandidateInsert.X86_64.localLoan s = ⟨l.state+72,32⟩
  record : CandidateInsert.X86_64.nodeLoan s = ⟨(memberArea l n).base,104⟩
  area : CandidateInsert.X86_64.lookupLoan s = native (lookupArea l k)
  patch : CandidateInsert.X86_64.tableLoan s = native (updates l k)

theorem InsertArgs.loans (arg : InsertArgs l k n s)
    (data : Scanned l i book d code k n (byteView s.mem)) : Loans l k n s := by
  have work : CandidateInsert.X86_64.scratch s = l.scratch.base := arg.first
  have loc : CandidateInsert.X86_64.lookup s = (lookupArea l k).base := arg.second
  have node : CandidateInsert.X86_64.node s = (memberArea l n).base := arg.third
  have state : CandidateInsert.X86_64.statePtr s = l.state := by
    rw [CandidateInsert.X86_64.statePtr,work,byteView_read64]
    exact data.state.data.state
  have identity : CandidateInsert.X86_64.localId s = l.state+72 := by
    rw [CandidateInsert.X86_64.localId,state]
    rfl
  have count : CandidateInsert.X86_64.count s ≤ 16 := by
    have small := (seededPrefix_seeded i n).1
    have eq := data.entries.size
    change (byteView s.mem).read64 ((lookupArea l k).base+48#64) = _ at eq
    rw [CandidateInsert.X86_64.count,CandidateInsert.X86_64.countAddress,loc,byteView_read64,eq,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact small
  refine ⟨work,loc,node,state,identity,count,?_,?_,?_,?_,?_⟩
  · rw [CandidateInsert.X86_64.contextLoan,work]
    rfl
  · rw [CandidateInsert.X86_64.localLoan,identity]
  · rw [CandidateInsert.X86_64.nodeLoan,node]
  · rw [CandidateInsert.X86_64.lookupLoan,loc]
    rfl
  · rw [CandidateInsert.X86_64.tableLoan,CandidateInsert.X86_64.countAddress,loc]
    rfl

theorem Loans.valid (h : Loans l k n s) (v : l.Valid d) (small : n < NodeFind.slotCount) :
    (CandidateInsert.X86_64.scratch s).toNat + 16 ≤ 2^64 ∧ (CandidateInsert.X86_64.statePtr s).toNat + 104 ≤ 2^64 ∧
    (CandidateInsert.X86_64.nodeLoan s).Valid ∧ (CandidateInsert.X86_64.lookupLoan s).Valid := by
  rw [h.work,h.state,h.record,h.area]
  have work := v.scratch.1
  have root : l.state.toNat + 245392 ≤ 2^64 := v.state.1
  have room := v.room
  unfold Crypto.Baseline.Region.Valid at work
  exact ⟨by omega,by omega,(node_inside v small).1,(lookup_inside v k).1⟩

theorem Loans.unchanged (h : Loans l k n s) (g : Space l d code)
    (small : n < NodeFind.slotCount)
    (hit : (CandidateInsert.X86_64.contextLoan s).Contains q ∨ (CandidateInsert.X86_64.localLoan s).Contains q ∨
      (CandidateInsert.X86_64.nodeLoan s).Contains q) :
    Reply.Data l q ∧ ¬ (CandidateInsert.X86_64.tableLoan s).Contains q := by
  rw [h.context,h.sourceId,h.record] at hit
  have v := g.valid
  have dis (b : (CandidateInsert.X86_64.tableLoan s).Contains q) : (lookupArea l k).Contains q := by
    rw [h.patch] at b
    exact (updates_inside v k).2 q b
  rcases hit with work | localId | node
  · have x := (work_inside g).2 q work
    exact ⟨.inr (.inl x),fun b => v.stateScratch q ⟨(lookup_inside v k).2 q (dis b),x⟩⟩
  · exact ⟨.inl ((local_inside v).2 q localId),fun b => local_apart v k q ⟨localId,dis b⟩⟩
  · exact ⟨.inl ((node_inside v small).2 q node),fun b => member_apart v small k q ⟨node,dis b⟩⟩

end Discv5.LookupStart.X86_64
