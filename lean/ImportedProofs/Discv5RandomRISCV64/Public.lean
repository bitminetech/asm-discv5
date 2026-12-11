import ImportedProofs.Discv5RandomRISCV64.PublicBlock

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (SameReseedPublic saveLocations frame traceCost)

set_option maxRecDepth 18000
set_option maxHeartbeats 3300000

theorem LoopRun.public {layout₁ ordinary₁ p₁ layout₂ ordinary₂ p₂ linked s t u v
    before₁ before₂ after₁ after₂ history₁ history₂ a b}
    (left : LoopRun layout₁ ordinary₁ p₁ linked s before₁ history₁ a u after₁)
    (right : LoopRun layout₂ ordinary₂ p₂ linked t before₂ history₂ b v after₂)
    (h : SameLoopPublic s t) : a = b ∧ u.reg 2 = v.reg 2 := by
  induction left generalizing t v before₂ after₂ history₂ b with
  | zero empty a =>
    cases right with
    | zero _ b =>
      have aobs := a.observations_no_data (fun i hi => by
        rw [List.mem_singleton] at hi
        exact hi.symm ▸ guard_no_data)
      have bobs := b.observations_no_data (fun i hi => by
        rw [List.mem_singleton] at hi
        exact hi.symm ▸ guard_no_data)
      exact ⟨aobs.trans bobs.symm,(guard_reg _ _).trans (h.stack.trans (guard_reg _ _).symm)⟩
    | more pos _ _ _ =>
      rw [← h.length,empty] at pos
      omega
  | more pos block effect _ ih =>
    cases right with
    | zero empty _ =>
      rw [h.length,empty] at pos
      omega
    | more _ rightBlock rightEffect rest =>
      obtain ⟨tail,stack⟩ := ih rest (h.advance effect rightEffect)
      have head := block.public rightBlock h
      exact ⟨by rw [head,tail],stack⟩

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2 = t.reg 2
  state : s.reg 10 = t.reg 10
  cursor : s.reg 11 = t.reg 11
  length : s.reg 12 = t.reg 12
  continuation : s.reg 1 = t.reg 1

theorem SamePublic.stackFrame {s t : CPU} (h : SamePublic s t) : frame s = frame t := by
  unfold frame
  rw [h.stack]

theorem SamePublic.start {linked : LinkedImage} {s t : CPU} (h : SamePublic s t) :
    SameLoopPublic (entered linked s) (entered linked t) := by
  obtain ⟨stackA,ak,ad,al,_⟩ := entry_registers linked s
  obtain ⟨bs,bk,bd,bl,_⟩ := entry_registers linked t
  exact ⟨stackA.trans (h.stackFrame.trans bs.symm),ak.trans (h.state.trans bk.symm),
    ad.trans (h.cursor.trans bd.symm),congrArg BitVec.toNat (al.trans (h.length.trans bl.symm))⟩

theorem restore_data_equal {linked : LinkedImage} {s t : CPU} (stack : s.reg 2 = t.reg 2) :
    Discv5.Reseed.RISCV64.dataTrace
      ((restoreBlock linked ++ [returnSite]).filterMap projectedInstruction) s =
    Discv5.Reseed.RISCV64.dataTrace
      ((restoreBlock linked ++ [returnSite]).filterMap projectedInstruction) t := by
  have realCode : (restoreBlock linked ++ [returnSite]).filterMap projectedInstruction =
      Discv5.Reseed.RISCV64.restoreOps := by
    rw [List.filterMap_append,← restore_instructions linked]
    rfl
  rw [realCode]
  rw [Discv5.Reseed.RISCV64.restore_opcodes,Discv5.Reseed.RISCV64.dataTrace_append,
    Discv5.Reseed.RISCV64.dataTrace_append]
  exact congrArg (· ++ []) (Discv5.Reseed.RISCV64.restore_public_data stack _
    Discv5.Reseed.RISCV64.restores_stack_not_written)

theorem WrapperRun.public {layout₁ ordinary₁ p₁ layout₂ ordinary₂ p₂ linked s t
    before₁ before₂ after₁ after₂ history₁ history₂ a b}
    (left : WrapperRun layout₁ ordinary₁ p₁ linked s before₁ history₁ a after₁)
    (right : WrapperRun layout₂ ordinary₂ p₂ linked t before₂ history₂ b after₂)
    (h : SamePublic s t) : a = b := by
  cases left with
  | intro _ entry₁ loop₁ restore₁ _ =>
    cases right with
    | intro _ entry₂ loop₂ restore₂ _ =>
      have entry : wrapperObservations s (entryBlock linked) = wrapperObservations t (entryBlock linked) := by
        rw [entry₁.observations,entry₂.observations,entry_accesses,entry_accesses,h.stackFrame]
      obtain ⟨body,stack⟩ := loop₁.public loop₂ h.start
      have restore := (restore₁.observations).trans
        ((congrArg (observedFromData (wrappedAddress linked) (restoreBlock linked ++ [returnSite]))
          (restore_data_equal (linked := linked) stack)).trans restore₂.observations.symm)
      rw [entry,body,restore]

theorem WrapperRun.timing {layout₁ ordinary₁ p₁ layout₂ ordinary₂ p₂ linked s t
    before₁ before₂ after₁ after₂ history₁ history₂ a b}
    (left : WrapperRun layout₁ ordinary₁ p₁ linked s before₁ history₁ a after₁)
    (right : WrapperRun layout₂ ordinary₂ p₂ linked t before₂ history₂ b after₂)
    (h : SamePublic s t) (charge : Access → Nat) : traceCost charge a = traceCost charge b := by
  rw [left.public right h]

end Discv5.Random.RISCV64
