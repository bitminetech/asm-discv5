import Proofs.Discv5NodeAddRISCV64FindPrepare
import Requirements.Discv5NodeFindRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem find_code_equal (base : Address) :
    Discv5.NodeFind.RISCV64.target (childPC base .find) = childPC base .equal := by
  unfold Discv5.NodeFind.RISCV64.target childPC childOffset
  rw [BitVec.sub_sub]
  rfl

theorem find_code_in {base a : Address}
    (code : Discv5.NodeFind.RISCV64.InputCode (childPC base .find) a) :
    Text base a := by
  rcases code with caller | nested
  · exact ⟨childCode base .find, by simp [codeRegions], caller⟩
  · have same : Discv5.NodeFind.RISCV64.calleeCode (childPC base .find) = childCode base .equal := by
      unfold Discv5.NodeFind.RISCV64.calleeCode childCode
      rw [find_code_equal]
    exact ⟨childCode base .equal, by simp [codeRegions], same ▸ nested⟩

structure FindLoans (p : Placement) (s t : Machine) : Prop where
  context : Discv5.NodeFind.RISCV64.context t = scratchBase s + 8#64
  needle : Discv5.NodeFind.RISCV64.needle t = enrBase s
  state : Discv5.NodeFind.RISCV64.statePointer p t = stateBase p s
  table : Discv5.NodeFind.RISCV64.tableLoan p t = tableLoan p s
  stack : (Discv5.NodeFind.RISCV64.stack t).base = (stack s).base

theorem find_loans {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    FindLoans p s (findEntered s t base) := by
  let u := findEntered s t base
  obtain ⟨stackReg,left,right⟩ := find_registers (base := base) sp
  have context : Discv5.NodeFind.RISCV64.context u = scratchBase s + 8#64 := by
    change (((findEntered s t base).regs.get? .x10).getD 0) + 8#64 = _
    rw [left]
    rfl
  have needle : Discv5.NodeFind.RISCV64.needle u = enrBase s := by
    change ((findEntered s t base).regs.get? .x11).getD 0 = _
    rw [right]
    rfl
  have memory : view p u = view p t := by
    unfold view
    have mem (a : Machine) : (entered base .find 76 a).mem = a.mem := rfl
    simp only [u, findEntered, mem, register_memory]
  have state : Discv5.NodeFind.RISCV64.statePointer p u = stateBase p s := by
    unfold Discv5.NodeFind.RISCV64.statePointer
    rw [context, memory]
    exact state_pointer entry frame
  have tab : Discv5.NodeFind.RISCV64.tableLoan p u = tableLoan p s := by
    simp only [Discv5.NodeFind.RISCV64.tableLoan, Discv5.NodeFind.RISCV64.table, state]
    rfl
  have localSp : (Discv5.Bucket.RISCV64.stack u).base = (stack s).base := by
    change ((findEntered s t base).regs.get? .x2).getD 0 - 112#64 = stackPointer s - 256#64
    rw [stackReg]
    change stackPointer s - 144#64 - 112#64 = stackPointer s - 256#64
    rw [BitVec.sub_sub]
    rfl
  exact ⟨context,needle,state,tab,localSp⟩

theorem find_stack_in {p : Placement} {s t : Machine} {a : Address}
    (loans : FindLoans p s t) (inside : (Discv5.NodeFind.RISCV64.stack t).Contains a) :
    (stack s).Contains a := by
  change (Discv5.NodeFind.RISCV64.stack t).base.toNat ≤ a.toNat ∧
    a.toNat < (Discv5.NodeFind.RISCV64.stack t).base.toNat + 112 at inside
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 256
  rw [loans.stack] at inside
  omega

theorem find_data_in {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : FindLoans p s t)
    (owned : Discv5.NodeFind.RISCV64.InputData p t a) :
    (scratch s).Contains a ∨ (enrInput s).Contains a ∨ (tableLoan p s).Contains a := by
  rcases owned with context | table | needle
  · have valid := entry.readValid (scratch s) (by simp [readRegions])
    change (scratchBase s).toNat + 32 ≤ 2^64 at valid
    have off : (scratchBase s + 8#64).toNat = (scratchBase s).toNat + 8 := by
      rw [BitVec.toNat_add]
      change ((scratchBase s).toNat + 8) % 2^64 = _
      rw [Nat.mod_eq_of_lt (by omega)]
    left
    change (Discv5.NodeFind.RISCV64.context t).toNat ≤ a.toNat ∧
      a.toNat < (Discv5.NodeFind.RISCV64.context t).toNat + 8 at context
    change (scratchBase s).toNat ≤ a.toNat ∧ a.toNat < (scratchBase s).toNat + 32
    rw [loans.context,off] at context
    omega
  · exact .inr (.inr (loans.table ▸ table))
  · right; left
    change (Discv5.NodeFind.RISCV64.needle t).toNat ≤ a.toNat ∧
      a.toNat < (Discv5.NodeFind.RISCV64.needle t).toNat + 32 at needle
    change (enrBase s).toNat ≤ a.toNat ∧ a.toNat < (enrBase s).toNat + 128
    rw [loans.needle] at needle
    omega

theorem find_kept {s t : Machine} (child : Discv5.NodeFind.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_,child.tags,child.effects,child.cycles,child.nondeterminism⟩
  intro r allowed
  apply child.registers r
  cases r <;> first | rfl | contradiction

end Discv5.NodeAdd.RISCV64
