import ImportedProofs.Discv5LookupStart.RISCV64Bounds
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

structure Loans (p : Placement) (l : Layout) (k : Fin 4) (n : Nat) (s : Machine) : Prop where
  work : CandidateInsert.RISCV64.scratch s = l.scratch.base
  loc : CandidateInsert.RISCV64.lookup s = (lookupArea l k).base
  node : CandidateInsert.RISCV64.node s = (memberArea l n).base
  state : mappedBytes (view p s) (CandidateInsert.RISCV64.context s) 8 = l.state
  identity : CandidateInsert.RISCV64.localId p s = l.state+72
  bound : CandidateInsert.RISCV64.count p s s ≤ 16
  context : CandidateInsert.RISCV64.contextLoan s = ⟨l.scratch.base+8,8⟩
  sourceId : CandidateInsert.RISCV64.localLoan p s = ⟨l.state+72,32⟩
  record : CandidateInsert.RISCV64.nodeLoan s = ⟨(memberArea l n).base,104⟩
  area : CandidateInsert.RISCV64.lookupLoan s = native (lookupArea l k)
  patch : CandidateInsert.RISCV64.tableLoan s = native (updates l k)

theorem InsertArgs.loans (arg : InsertArgs l k n s)
    (data : Scanned l i book d code k n (ramView p s)) : Loans p l k n s := by
  have work : CandidateInsert.RISCV64.scratch s = l.scratch.base := by rw [CandidateInsert.RISCV64.scratch,arg.first]; rfl
  have loc : CandidateInsert.RISCV64.lookup s = (lookupArea l k).base := by rw [CandidateInsert.RISCV64.lookup,arg.second]; rfl
  have node : CandidateInsert.RISCV64.node s = (memberArea l n).base := by rw [CandidateInsert.RISCV64.node,arg.third]; rfl
  have state : mappedBytes (view p s) (CandidateInsert.RISCV64.context s) 8 = l.state := by
    rw [CandidateInsert.RISCV64.context,work,← view_word]
    exact data.state.data.state
  have identity : CandidateInsert.RISCV64.localId p s = l.state+72 := by
    rw [CandidateInsert.RISCV64.localId,state]
    rfl
  have count : CandidateInsert.RISCV64.count p s s ≤ 16 := by
    have small := (seededPrefix_seeded i n).1
    have eq := data.entries.size
    change (ramView p s).read64 ((lookupArea l k).base+48#64) = _ at eq
    rw [CandidateInsert.RISCV64.count,CandidateInsert.RISCV64.countAddress,loc,← view_word,eq,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact small
  refine ⟨work,loc,node,state,identity,count,?_,?_,?_,?_,?_⟩
  · rw [CandidateInsert.RISCV64.contextLoan,CandidateInsert.RISCV64.context,work]
    rfl
  · rw [CandidateInsert.RISCV64.localLoan,identity]
  · rw [CandidateInsert.RISCV64.nodeLoan,node]
  · rw [CandidateInsert.RISCV64.lookupLoan,loc]
    rfl
  · rw [CandidateInsert.RISCV64.tableLoan,CandidateInsert.RISCV64.countAddress,loc]
    rfl

theorem Loans.valid (h : Loans p l k n s) (v : l.Valid d) (small : n < NodeFind.slotCount) :
    (CandidateInsert.RISCV64.scratch s).toNat + 16 ≤ 2^64 ∧ (mappedBytes (view p s) (CandidateInsert.RISCV64.context s) 8).toNat + 104 ≤ 2^64 ∧
    (CandidateInsert.RISCV64.nodeLoan s).Valid ∧ (CandidateInsert.RISCV64.lookupLoan s).Valid := by
  rw [h.work,h.state,h.record,h.area]
  have work := v.scratch.1
  have root : l.state.toNat + 245392 ≤ 2^64 := v.state.1
  have room := v.room
  unfold Crypto.Baseline.Region.Valid at work
  exact ⟨by omega,by omega,(node_inside v small).1,(lookup_inside v k).1⟩

theorem Loans.unchanged (h : Loans p l k n s) (g : Space l d code)
    (small : n < NodeFind.slotCount)
    (hit : (CandidateInsert.RISCV64.contextLoan s).Contains q ∨ (CandidateInsert.RISCV64.localLoan p s).Contains q ∨
      (CandidateInsert.RISCV64.nodeLoan s).Contains q) :
    Reply.Data l q ∧ ¬ (CandidateInsert.RISCV64.tableLoan s).Contains q := by
  rw [h.context,h.sourceId,h.record] at hit
  have v := g.valid
  have dis (b : (CandidateInsert.RISCV64.tableLoan s).Contains q) : (lookupArea l k).Contains q := by
    rw [h.patch] at b
    exact (updates_inside v k).2 q b
  rcases hit with work | localId | node
  · have x := (work_inside g).2 q work
    exact ⟨.inr (.inl x),fun b => v.stateScratch q ⟨(lookup_inside v k).2 q (dis b),x⟩⟩
  · exact ⟨.inl ((local_inside v).2 q localId),fun b => local_apart v k q ⟨localId,dis b⟩⟩
  · exact ⟨.inl ((node_inside v small).2 q node),fun b => member_apart v small k q ⟨node,dis b⟩⟩

end Discv5.LookupStart.RISCV64
