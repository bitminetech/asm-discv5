import Proofs.Discv5NodesRecordInsertLoan
import Proofs.Discv5NodesRecordRISCV64FindAccess
import Proofs.Discv5NodesRecordRISCV64InsertFrame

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
open Discv5.CandidateInsert.RISCV64

theorem insert_entry {l : Layout} {s : Machine} {p : Placement} {base : Address}
    {idx : Nat} (v : l.Valid) (arch : l.target = .riscv64) (slot : l.lookupIndex = some idx)
    (sp : s.regs.get? .x2 = some l.childSP)
    (workAt : s.regs.get? .x10 = some l.workspace.base)
    (rowAt : s.regs.get? .x11 = some l.lookup)
    (nodeAt : s.regs.get? .x12 = some l.view.base)
    (ptr : (reader p s).word (l.workspace.base+8#64) = l.state)
    (bound : peerCount (reader p s) l.lookup ≤ 16)
    (pc : s.regs.get? .PC = some base)
    (textValid : ∀ r ∈ text base, r.Valid)
    (textDisjoint : (text base).Pairwise Region.Disjoint)
    (alignment : base.toNat % 4 = 0)
    (calleeBelow : 10272 ≤ base.toNat)
    (loaded : CandidateInsert.RISCV64.ImageLoaded p s base image)
    (calleeLoaded : ∀ callee, CandidateInsert.RISCV64.ImageLoaded p s (CandidateInsert.RISCV64.childPC base callee) (childImage callee))
    (saved : ∀ i < 13, ∃ value, savedGpr s i = some value)
    (linkReg : s.regs.get? .x1 = some (link s))
    (linkAligned : (link s).toNat % 2 = 0)
    (linkExecutable : p.executable (link s))
    (linkOutside : ¬InputCode base (link s))
    (platform : Boundary p s base) :
    CandidateInsert.RISCV64.Entry p s base := by
  have work : scratch s = l.workspace.base := by simp [scratch,workAt]
  have row : lookup s = l.lookup := by simp [lookup,rowAt]
  have buf : node s = l.view.base := by simp [node,nodeAt]
  have stk : stackPointer s = l.childSP := by simp [stackPointer,sp]
  have room : 224 ≤ l.childSP.toNat :=
    Nat.le_trans (show 224 ≤ l.target.decoderBytes by rw [arch]; decide) (Layout.child_room v)
  have alignSP := Layout.child_alignment v
  rw [arch] at alignSP
  have state : mappedBytes (view p s) (context s) 8 = l.state := by
    rw [context,work]
    exact ptr
  have ctx : contextLoan s = l.stateField := by
    rw [contextLoan,context,work]; rfl
  have id : localLoan p s = l.selfId := by rw [localLoan,localId,state]; rfl
  have data : nodeLoan s = l.view := by rw [nodeLoan,buf]; rfl
  have table : Inside (lookupLoan s) l.stateRegion := by
    rw [lookupLoan,row]
    exact Layout.lookup_region v slot
  have limit : CandidateInsert.RISCV64.count p s s ≤ 16 := by
    rw [CandidateInsert.RISCV64.count,countAddress,row]
    exact bound
  refine ⟨pc,textValid,textDisjoint,alignment,calleeBelow,loaded,calleeLoaded,?_,?_,?_,?_,?_,?_,
    table.1,?_,?_,limit,?_,?_,?_,?_,?_,saved,linkReg,linkAligned,linkExecutable,linkOutside,platform⟩
  · rw [work]; exact workAt
  · rw [row]; exact rowAt
  · rw [buf]; exact nodeAt
  · rw [work]; exact (Layout.insert_room v).1
  · rw [state]; exact (Layout.insert_room v).2
  · rw [data]; exact (Layout.view_inside v).1
  · rw [row]; exact (Layout.lookup_bounds v slot).2.2.2.2
  · rw [context,work]; exact Layout.field_aligned v
  · rw [stk]; exact sp
  · rw [stk]; exact room
  · rw [stk]; exact alignSP
  · intro a hit
    rw [ctx,id,data]
    exact Layout.stable_insert v slot (insert_spill v arch sp row a hit)
  · intro a hit h
    have k : l.childStack.Contains a := by
      rcases hit with one|two
      · simp only [callerStack,stk] at one
        exact (Layout.child_loan v (n := 112) (by rw [arch]; decide)).2 a one
      · simp only [childStack,stk,Region.Contains] at two
        apply (Layout.child_loan v (n := 224) (by rw [arch]; decide)).2
        change (l.childSP-224#64).toNat ≤ a.toNat ∧ a.toNat < (l.childSP-224#64).toNat+224
        omega
    exact v.stateStack a (table.2 a h) ((Layout.stack_partition v).2.2.1.2 a k)

end Discv5.NodesRecord.RISCV64
