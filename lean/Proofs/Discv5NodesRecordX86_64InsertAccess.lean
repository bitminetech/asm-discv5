import Proofs.Discv5NodesRecordInsertLoan
import Proofs.Discv5NodesRecordX86_64FindAccess
import Proofs.Discv5NodesRecordX86_64InsertFrame

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode.X86_64 (reader)
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateInsert.X86_64

theorem insert_entry {l : Layout} {s : Cpu} {authority : CandidateFind.X86_64.Authority}
    {idx : Nat} (v : l.Valid) (arch : l.target = .x86_64) (slot : l.lookupIndex = some idx)
    (sp : s.regs.rsp = l.childSP)
    (work : scratch s = l.workspace.base) (row : lookup s = l.lookup) (buf : node s = l.view.base)
    (ptr : (reader s).word (l.workspace.base+8#64) = l.state)
    (bound : peerCount (reader s) l.lookup ≤ 16)
    (running : s.ms = none)
    (directionClear : s.flags.df = false)
    (callerImage : CandidateInsert.X86_64.ImageLoaded s.rip s.mem)
    (equalImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalPC s.rip) s.mem)
    (findImage : Discv5.CandidateFind.X86_64.ImageLoaded (findPC s.rip) s.mem)
    (closerImage : Discv5.Model.Closer.X86_64.ImageLoaded (closerPC s.rip) s.mem)
    (copyImage : Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) s.mem)
    (codeBelow : 11264 ≤ s.rip.toNat)
    (codeValid : ∀ r ∈ code s.rip, r.Valid)
    (safe : ∀ r ∈ code s.rip, r.Disjoint l.childStack ∧ r.Disjoint l.stateRegion)
    (executable : ∀ r ∈ code s.rip, Executable authority.toAuthority r)
    (read : Readable authority.toAuthority l.stack)
    (workRead : Readable authority.toAuthority l.workspace)
    (stateRead : Readable authority.toAuthority l.stateRegion)
    (write : ∀ a, l.childStack.Contains a ∨ l.candidates.Contains a → authority.write a)
    (canon : canonical (continuation s) = true) (exec : authority.exec (continuation s))
    (outside : (∀ r ∈ code s.rip, ¬r.Contains (continuation s)) ∧
      ¬l.childStack.Contains (continuation s) ∧ ¬l.stateRegion.Contains (continuation s)) :
    CandidateInsert.X86_64.Entry authority s := by
  have room : 128 ≤ l.childSP.toNat :=
    Nat.le_trans (show 128 ≤ l.target.decoderBytes by rw [arch]; decide) (Layout.child_room v)
  have alignSP := Layout.child_alignment v
  rw [arch] at alignSP
  have state : statePtr s = l.state := by
    rw [statePtr,work]
    exact ptr
  have ctx : contextLoan s = l.stateField := by
    rw [contextLoan,work]; rfl
  have id : localLoan s = l.selfId := by rw [localLoan,localId,state]; rfl
  have data : nodeLoan s = l.view := by rw [nodeLoan,buf]; rfl
  have table : Inside (lookupLoan s) l.stateRegion := by
    rw [lookupLoan,row]
    exact Layout.lookup_region v slot
  have limit : CandidateInsert.X86_64.count s ≤ 16 := by
    rw [CandidateInsert.X86_64.count,countAddress,row]
    exact bound
  have k : Inside (CandidateInsert.X86_64.stack s) l.childStack := by
    rw [CandidateInsert.X86_64.stack,sp]
    exact Layout.child_loan (n := 128) v (by rw [arch]; decide)
  have loan : tableLoan s = l.candidates := by rw [tableLoan,countAddress,row]; rfl
  have sep := Layout.stack_separation v (.inr (.inl table)) k
  have ret : returnSlot s = l.link := by rw [returnSlot,sp,Layout.link,arch]; rfl
  have bytes := (Layout.stack_partition v).2.1
  refine ⟨running,directionClear,callerImage,equalImage,findImage,closerImage,copyImage,codeBelow,
    codeValid,?_,?_,?_,?_,?_,table.1,?_,limit,executable,?_,?_,?_,sep,canon,exec,?_⟩
  · rw [sp]; exact room
  · rw [sp]; exact alignSP
  · rw [work]; exact (Layout.insert_room v).1
  · rw [state]; exact (Layout.insert_room v).2
  · rw [data]; exact (Layout.view_inside v).1
  · rw [ret]; exact bytes.1
  · rw [ctx,id,data,ret]
    intro r hr a hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    · exact workRead a ((Layout.field_inside v).2 a hit)
    · exact stateRead a ((Layout.self_inside v).2 a hit)
    · exact workRead a ((Layout.view_inside v).2 a hit)
    · exact stateRead a (table.2 a hit)
    · exact read a ((Layout.stack_partition v).2.2.1.2 a (k.2 a hit))
    · exact read a (bytes.2 a hit)
  · rw [loan]
    exact fun a h => write a (h.imp (k.2 a) (fun z => z))
  · rw [ctx,id,data,loan,ret]
    intro r hr
    rcases List.mem_append.mp hr with text | data
    · obtain ⟨stk,st⟩ := safe r text
      exact ⟨fun a h y => stk a h (k.2 a y),fun a h y => st a h ((Layout.array_inside v slot).2 a y)⟩
    · apply Layout.insert_disjoint v slot k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at data
      exact data
  · intro r hr
    rcases List.mem_append.mp hr with text|data
    · exact outside.1 r text
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at data
      rcases data with rfl|rfl
      · exact fun h => outside.2.1 (k.2 _ h)
      · rw [loan]
        exact fun h => outside.2.2 ((Layout.array_inside v slot).2 _ h)

end Discv5.NodesRecord.X86_64
