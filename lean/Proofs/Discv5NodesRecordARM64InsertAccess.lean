import Proofs.Discv5NodesRecordInsertLoan
import Proofs.Discv5NodesRecordARM64FindAccess
import Proofs.Discv5NodesRecordARM64InsertFrame

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode.ARM64 (reader)
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateInsert.ARM64

theorem insert_entry {l : Layout} {s : State}
    {idx : Nat} (v : l.Valid) (arch : l.target = .arm64) (slot : l.lookupIndex = some idx)
    (sp : s.sp = l.childSP)
    (work : scratch s = l.workspace.base) (row : lookup s = l.lookup) (buf : node s = l.view.base)
    (ptr : (reader s).word (l.workspace.base+8#64) = l.state)
    (bound : peerCount (reader s) l.lookup ≤ 16)
    (live : s.status = .Running)
    (callerImage : CandidateInsert.ARM64.ImageLoaded s.pc s.mem)
    (equalImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (equalAddress s.pc) s.mem)
    (findImage : Discv5.CandidateFind.ARM64.ImageLoaded (findAddress s.pc) s.mem)
    (closerImage : Discv5.Model.Closer.ARM64.ImageLoaded (closerAddress s.pc) s.mem)
    (copyImage : Discv5.Copy.ARM64.ImageLoaded (copyAddress s.pc) s.mem)
    (codeBelow : 11776 ≤ s.pc.toNat)
    (codeValid : ∀ r ∈ code s.pc, r.Valid)
    (safe : ∀ r ∈ code s.pc, r.Disjoint l.childStack ∧ r.Disjoint l.stateRegion)
    (read : ReadLoan s.mem l.childStack) (write : WriteLoan s.mem l.childStack)
    (scratchRead : ReadLoan s.mem l.workspace) (stateRead : ReadLoan s.mem l.stateRegion)
    (stateWrite : WriteLoan s.mem l.stateRegion)
    (align : (returnPC s).toNat % 4 = 0) (exec : s.mem.canExec (returnPC s) 4 = true)
    (outside : ∀ i < 4, let a := returnPC s + BitVec.ofNat 64 i
      (∀ r ∈ code s.pc, ¬r.Contains a) ∧ ¬l.childStack.Contains a ∧ ¬l.stateRegion.Contains a) :
    CandidateInsert.ARM64.Entry s := by
  have room : 192 ≤ l.childSP.toNat :=
    Nat.le_trans (show 192 ≤ l.target.decoderBytes by rw [arch]; decide) (Layout.child_room v)
  have alignSP := Layout.child_alignment v
  rw [arch] at alignSP
  have state : statePtr s = l.state := by
    rw [statePtr,work]
    exact ptr
  have ctx : scratchLoan s = l.stateField := by
    rw [scratchLoan,work]; rfl
  have id : localLoan s = l.selfId := by rw [localLoan,localId,state]; rfl
  have data : nodeLoan s = l.view := by rw [nodeLoan,buf]; rfl
  have table : Inside (lookupLoan s) l.stateRegion := by
    rw [lookupLoan,row]
    exact Layout.lookup_region v slot
  have limit : CandidateInsert.ARM64.count s ≤ 16 := by
    rw [CandidateInsert.ARM64.count,countAddress,row]
    exact bound
  have k : Inside (CandidateInsert.ARM64.stack s) l.childStack := by
    rw [CandidateInsert.ARM64.stack,sp]
    exact Layout.child_loan (n := 192) v (by rw [arch]; decide)
  have loan : tableLoan s = l.candidates := by rw [tableLoan,countAddress,row]; rfl
  have sep := Layout.stack_separation v (.inr (.inl table)) k
  refine ⟨live,callerImage,equalImage,findImage,closerImage,copyImage,codeBelow,codeValid,
    ?_,?_,read_block (r := stack s) (read _ k),write _ k,?_,?_,?_,table.1,?_,?_,?_,?_,?_,limit,
    ?_,sep,align,exec,?_⟩
  · rw [sp]; exact room
  · rw [sp]; exact alignSP
  · rw [work]; exact (Layout.insert_room v).1
  · rw [state]; exact (Layout.insert_room v).2
  · rw [data]; exact (Layout.view_inside v).1
  · rw [ctx]; exact scratchRead _ (Layout.field_inside v)
  · rw [localId,state]; exact stateRead _ (Layout.self_inside v)
  · rw [buf]; exact scratchRead _ (Layout.view_inside v)
  · exact stateRead _ table
  · rw [loan]; exact stateWrite _ (Layout.array_inside v slot)
  · rw [ctx,id,data,loan]
    intro r hr
    rcases List.mem_append.mp hr with text | data
    · obtain ⟨stk,st⟩ := safe r text
      exact ⟨fun a h y => stk a h (k.2 a y),fun a h y => st a h ((Layout.array_inside v slot).2 a y)⟩
    · apply Layout.insert_disjoint v slot k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at data
      exact data.imp_right (fun h => h.imp_right Or.inl)
  · intro i hi
    obtain ⟨text,stk,st⟩ := outside i hi
    rw [loan]
    exact ⟨text,fun h => stk (k.2 _ h),fun h => st ((Layout.array_inside v slot).2 _ h)⟩

end Discv5.NodesRecord.ARM64
