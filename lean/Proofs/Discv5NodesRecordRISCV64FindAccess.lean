import Proofs.Discv5NodesRecordFindLoan
import Proofs.Discv5NodesRecordRISCV64FindFrame

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.OnAddNode.RISCV64 (reader)
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64 (Kept)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateFind.RISCV64

theorem find_entry {l : Layout} {initial : Machine} {request : Request} {s : Machine} {base : Address} {p : Placement}
    {idx : Nat} (v : l.Valid) (arch : l.target = .riscv64) (slot : l.lookupIndex = some idx)
    (prior : Initial l (reader p initial) request)
    (before : Unchanged l (reader p s) (reader p initial))
    (pc : s.regs.get? .PC = some base) (aligned : base.toNat % 4 = 0)
    (sp : s.regs.get? .x2 = some l.childSP)
    (left : s.regs.get? .x10 = some l.lookup)
    (right : s.regs.get? .x11 = some l.view.base)
    (caller : Loaded p s base)
    (callee : Model.ByteEqual.RISCV64.ImageMapped (view p s) (target base))
    (valid : (CandidateFind.RISCV64.callerCode base).Valid)
    (child : (calleeCode base).Valid)
    (below : 10048 ≤ base.toNat)
    (apart : (calleeCode base).Disjoint (CandidateFind.RISCV64.callerCode base))
    (code : (CandidateFind.RISCV64.callerCode base).Disjoint l.childStack)
    (other : (calleeCode base).Disjoint l.childStack)
    (lr : s.regs.get? .x1 = some (link s)) (align : (link s).toNat % 2 = 0)
    (exec : p.executable (link s)) (ret : ¬InputCode base (link s))
    (away : ∀ i < 4, ¬l.childStack.Contains (link s + BitVec.ofNat 64 i))
    (saved : ∀ i < 13, ∃ value, savedGpr s i = some value)
    (platform : Boundary p s base) :
    CandidateFind.RISCV64.Entry p s base := by
  have row : lookup s = l.lookup := by simp [lookup,left]
  have query : needle s = l.view.base := by simp [needle,right]
  have stackAt : stackPointer s = l.childSP := by simp [stackPointer,sp]
  have k := find_spill v arch sp
  have room : 112 ≤ l.childSP.toNat :=
    Nat.le_trans (show 112 ≤ l.target.decoderBytes by rw [arch]; decide) (Layout.child_room v)
  have alignedSP := Layout.child_alignment v
  rw [arch] at alignedSP
  have table : Inside (tableLoan s) l.stateRegion := by
    rw [tableLoan,row]
    exact Layout.lookup_region v slot
  have id : Inside (needleLoan s) l.workspace := by
    rw [needleLoan,query]
    exact Layout.query_inside v
  have limit : CandidateFind.RISCV64.count p s ≤ 16 := by
    rw [CandidateFind.RISCV64.count,countAddress,row]
    exact before.limit v prior slot
  have tSep := Layout.stack_separation v (.inr (.inl table)) k
  have nSep := Layout.stack_separation v (.inl id) k
  refine ⟨pc,aligned,valid,child,below,caller,callee,apart,?_,?_,?_,?_,?_,?_,table.1,id.1,?_,
    limit,lr,align,exec,⟨ret,fun i hi hit => away i hi (k.2 _ hit)⟩,saved,platform⟩
  · rw [stackAt]; exact sp
  · rw [stackAt]; exact alignedSP
  · rw [stackAt]; exact room
  · intro a hit
    exact ⟨fun h => h.elim (fun x => code a x (k.2 a hit)) (fun x => other a x (k.2 a hit)),
      fun h => h.elim (fun x => tSep a x hit) (fun x => nSep a x hit)⟩
  · rw [row]; exact left
  · rw [query]; exact right
  · rw [countAddress,row]; exact Layout.count_alignment v slot

end Discv5.NodesRecord.RISCV64
