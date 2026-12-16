import Proofs.Discv5NodesRecordFindLoan
import Proofs.Discv5NodesRecordX86_64FindFrame

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode.X86_64 (reader)
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateFind.X86_64

theorem find_entry {l : Layout} {initial : Cpu} {request : Request} {s : Cpu} {auth : Authority}
    {idx : Nat} (v : l.Valid) (arch : l.target = .x86_64) (slot : l.lookupIndex = some idx)
    (prior : Initial l (reader initial) request)
    (before : Unchanged l (reader s) (reader initial))
    (running : s.ms = none) (sp : s.regs.rsp = l.childSP)
    (row : lookup s = l.lookup) (query : needle s = l.view.base)
    (caller : CandidateFind.X86_64.ImageLoaded s.rip s.mem)
    (callee : Model.ByteEqual.X86_64.ImageLoaded (target s.rip) s.mem)
    (valid : (CandidateFind.X86_64.callerCode s).Valid)
    (child : (calleeCode s).Valid)
    (below : 11072 ≤ s.rip.toNat)
    (apart : (calleeCode s).Disjoint (CandidateFind.X86_64.callerCode s))
    (code : (CandidateFind.X86_64.callerCode s).Disjoint l.childStack)
    (other : (calleeCode s).Disjoint l.childStack)
    (clear : s.flags.df = false)
    (callerExec : Executable auth.toAuthority (CandidateFind.X86_64.callerCode s))
    (calleeExec : Executable auth.toAuthority (calleeCode s))
    (scratch : Readable auth.toAuthority l.workspace)
    (state : Readable auth.toAuthority l.stateRegion)
    (read : Readable auth.toAuthority l.stack)
    (write : ∀ a, l.childStack.Contains a → auth.write a)
    (canon : canonical (continuation s) = true) (exec : auth.exec (continuation s))
    (ret : ¬(CandidateFind.X86_64.callerCode s).Contains (continuation s) ∧
      ¬(calleeCode s).Contains (continuation s)) :
    CandidateFind.X86_64.Entry auth s := by
  have k := find_spill v arch sp
  have room : 64 ≤ l.childSP.toNat :=
    Nat.le_trans (show 64 ≤ l.target.decoderBytes by rw [arch]; decide) (Layout.child_room v)
  have alignedSP := Layout.child_alignment v
  rw [arch] at alignedSP
  have table : Inside (tableLoan s) l.stateRegion := by
    rw [tableLoan,row]
    exact Layout.lookup_region v slot
  have id : Inside (needleLoan s) l.workspace := by
    rw [needleLoan,query]
    exact Layout.query_inside v
  have limit : CandidateFind.X86_64.count s ≤ 16 := by
    rw [CandidateFind.X86_64.count,countAddress,row]
    exact before.limit v prior slot
  have tSep := Layout.stack_separation v (.inr (.inl table)) k
  have nSep := Layout.stack_separation v (.inl id) k
  have retSlot : returnSlot s = l.link := by rw [returnSlot,sp,Layout.link,arch]; rfl
  have returned := (Layout.stack_partition v).2.1
  refine ⟨running,caller,callee,valid,child,below,apart,?_,?_,clear,?_,id.1,table.1,limit,
    callerExec,calleeExec,fun a h => scratch a (id.2 a h),fun a h => state a (table.2 a h),
    fun a h => read a ((Layout.stack_partition v).2.2.1.2 a (k.2 a h)),
    fun a h => write a (k.2 a h),?_,?_,canon,exec,ret⟩
  · rw [sp]; exact room
  · rw [sp]; exact alignedSP
  · rw [retSlot]; exact returned.1
  · rw [retSlot]; exact fun a hit => read a (returned.2 a hit)
  · intro a hit
    rw [retSlot]
    exact ⟨fun h => code a h (k.2 a hit),fun h => other a h (k.2 a hit),
      fun h => nSep a h hit,fun h => tSep a h hit,(Layout.stack_partition v).2.2.2.2.1 a (k.2 a hit)⟩

end Discv5.NodesRecord.X86_64
