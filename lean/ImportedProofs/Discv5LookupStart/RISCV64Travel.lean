import ImportedProofs.Discv5LookupStart.RISCV64Head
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

structure Travel (s t : Machine) : Prop where
  sp : t.regs.get? .x2 = s.regs.get? .x2
  work : t.regs.get? .x26 = s.regs.get? .x26
  fixed : fixedRegs t = fixedRegs s
  live : Known s → Known t
  mem : t.mem = s.mem
  target : t.regs.get? .x9 = s.regs.get? .x9

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Pinned p base l code initial q s) (atPC : t.regs.get? .PC = some u) :
    Pinned p base l code initial u t := by
  refine ⟨atPC,step.sp.trans h.sp,step.work.trans h.work,
    step.fixed.trans h.fixed,step.live h.live,?_,step.target.trans h.target⟩
  have viewEq : ramView p t = ramView p s := by unfold ramView view; rw [step.mem]
  rw [viewEq]
  exact h.frame

theorem Travel.data (step : Travel s t) (p : Placement) :
    (ramView p t) = (ramView p s) := by
  unfold ramView view; rw [step.mem]

theorem travel_activeState (s : Machine) (base v : Address) :
    Travel s (activeState base v s) ∧
    (activeState base v s).regs.get? .x18 = s.regs.get? .x18 ∧
    (activeState base v s).regs.get? .x19 = s.regs.get? .x19 := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_⟩,?_,?_⟩
  ·
    unfold activeState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold activeState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold activeState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold activeState branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold activeState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold activeState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold activeState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_advanced (s : Machine) (base slot v : Address) :
    Travel s (advanced base slot v s) := by
  refine ⟨?_,?_,?_,?_,rfl,?_⟩
  ·
    unfold advanced branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold advanced branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold advanced branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold advanced branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold advanced branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_marked (s : Machine) (base : Address) (v : BitVec 8) :
    Travel s (marked base v s) ∧
    (marked base v s).regs.get? .x18 = s.regs.get? .x18 ∧
    (marked base v s).regs.get? .x20 = s.regs.get? .x20 ∧
    (marked base v s).regs.get? .x21 = s.regs.get? .x21 := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_⟩,?_,?_,?_⟩
  ·
    unfold marked branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold marked branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold marked branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold marked branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold marked branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold marked branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold marked branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold marked branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_stepped (s : Machine) (base slot v : Address) :
    Travel s (stepped base slot v s) ∧
    (stepped base slot v s).regs.get? .x18 = s.regs.get? .x18 := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_⟩,?_⟩
  ·
    unfold stepped branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold stepped branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold stepped branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold stepped branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold stepped branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold stepped branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_nodes (s : Machine) (base v : Address) :
    Travel s (nodes base v s) ∧
    (nodes base v s).regs.get? .x18 = s.regs.get? .x18 := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_⟩,?_⟩
  ·
    unfold nodes
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold nodes
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold nodes
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold nodes
    iterate 5 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold nodes
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold nodes
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

end Discv5.LookupStart.RISCV64
