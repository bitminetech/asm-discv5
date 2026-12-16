import Proofs.Discv5NodesRecordFindLoan
import Proofs.Discv5NodesRecordARM64FindFrame
import Proofs.Discv5ENREndpointARM64Steps

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode.ARM64 (reader)
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateFind.ARM64

def ReadLoan (m : Memory) (region : Region) : Prop :=
  ∀ r, Inside r region → m.canRead r.base r.size = true

def WriteLoan (m : Memory) (region : Region) : Prop :=
  ∀ r, Inside r region → m.canWrite r.base r.size = true

theorem read_block {m : Memory} {r : Region} (read : m.canRead r.base r.size = true) :
    Model.ByteEqual.ARM64.readable m r.base r.size :=
  fun i hi => ENREndpoint.ARM64.canRead_slice _ _ i 1 r.size (by omega) read

theorem find_entry {l : Layout} {initial : State} {request : Request} {s : State}
    {idx : Nat} (v : l.Valid) (arch : l.target = .arm64) (slot : l.lookupIndex = some idx)
    (prior : Initial l (reader initial) request)
    (before : Unchanged l (reader s) (reader initial))
    (running : s.status = .Running) (sp : s.sp = l.childSP)
    (row : lookup s = l.lookup) (query : needle s = l.view.base)
    (caller : CandidateFind.ARM64.ImageLoaded s.pc s.mem)
    (callee : Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem)
    (valid : (CandidateFind.ARM64.callerCode s).Valid)
    (child : (calleeCode s).Valid)
    (below : 11456 ≤ s.pc.toNat)
    (apart : (calleeCode s).Disjoint (CandidateFind.ARM64.callerCode s))
    (code : (CandidateFind.ARM64.callerCode s).Disjoint l.childStack)
    (other : (calleeCode s).Disjoint l.childStack)
    (scratch : ReadLoan s.mem l.workspace)
    (state : ReadLoan s.mem l.stateRegion)
    (read : ReadLoan s.mem l.childStack) (write : WriteLoan s.mem l.childStack)
    (ret : ¬(CandidateFind.ARM64.callerCode s).Contains (returnPC s) ∧
      ¬(calleeCode s).Contains (returnPC s))
    (align : (returnPC s).toNat % 4 = 0) (exec : s.mem.canExec (returnPC s) 4 = true) :
    CandidateFind.ARM64.Entry s := by
  have k := find_spill v arch sp
  have room : 96 ≤ l.childSP.toNat :=
    Nat.le_trans (show 96 ≤ l.target.decoderBytes by rw [arch]; decide) (Layout.child_room v)
  have alignedSP := Layout.child_alignment v
  rw [arch] at alignedSP
  have table : Inside (tableLoan s) l.stateRegion := by
    rw [tableLoan,row]
    exact Layout.lookup_region v slot
  have id : Inside (needleLoan s) l.workspace := by
    rw [needleLoan,query]
    exact Layout.query_inside v
  have limit : CandidateFind.ARM64.count s ≤ 16 := by
    rw [CandidateFind.ARM64.count,countAddress,row]
    exact before.limit v prior slot
  have tSep := Layout.stack_separation v (.inr (.inl table)) k
  have nSep := Layout.stack_separation v (.inl id) k
  refine ⟨running,caller,callee,valid,child,below,apart,by rw [sp]; exact room,?_,?_,write _ k,
    id.1,table.1,limit,?_,?_,?_,fun a hit h => code a hit (k.2 a h),
    fun a hit h => other a hit (k.2 a h),nSep,tSep,ret,align,exec⟩
  · rw [sp]; exact alignedSP
  · exact read_block (r := stack s) (read _ k)
  · rw [countAddress,row]; exact state _ (Layout.candidate_count v slot)
  · exact read_block (r := needleLoan s) (scratch _ id)
  · intro i hi
    rw [row]
    exact read_block (r := ⟨Reference.CandidateFind.slotAddress l.lookup i,32⟩)
      (state _ (Layout.candidate_id v slot (Nat.lt_of_lt_of_le hi limit)))

end Discv5.NodesRecord.ARM64
