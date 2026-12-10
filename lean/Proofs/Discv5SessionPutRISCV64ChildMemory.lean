import Proofs.Discv5SessionPutRISCV64ChildScalar
import Proofs.Discv5SessionPutRISCV64FindAlignment

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (patchRAM)

private theorem read_value {s : Machine} {gpr : regidx} {value : Address} {slot : Option Address}
    (read : (rX_bits gpr).run s = .ok value s)
    (link : (rX_bits gpr).run s = match slot with
      | some x => .ok x s
      | none => .error .Unreachable s) :
    value = slot.getD 0 := by
  rw [link] at read
  cases slot with
  | none => cases read
  | some a => cases read; rfl

private theorem caller_base_value {s : Machine} {gpr : BitVec 5} {value : Address}
    (role : gpr = 2#5 ∨ gpr = 19#5 ∨ gpr = 26#5)
    (read : (rX_bits (.Regidx gpr)).run s = .ok value s) :
    value = if gpr = 2#5 then Discv5.SessionFind.RISCV64.stackPointer s
      else if gpr = 19#5 then (s.regs.get? .x19).getD 0 else (s.regs.get? .x26).getD 0 := by
  rcases role with rfl | rfl | rfl
  all_goals simp only [show (19#5 : BitVec 5) ≠ 2#5 by decide, show (26#5 : BitVec 5) ≠ 2#5 by decide,
    show (26#5 : BitVec 5) ≠ 19#5 by decide, if_true, if_false, Discv5.SessionFind.RISCV64.stackPointer]
  · apply read_value (slot := s.regs.get? .x2) read
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
    rw [read_result .x2 s]
    cases s.regs.get? .x2 <;> rfl
  · apply read_value (slot := s.regs.get? .x19) read
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
    rw [read_result .x19 s]
    cases s.regs.get? .x19 <;> rfl
  · apply read_value (slot := s.regs.get? .x26) read
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
    rw [read_result .x26 s]
    cases s.regs.get? .x26 <;> rfl

private theorem compare_base_value {s : Machine} {gpr : BitVec 5} {value : Address}
    (role : gpr = 10#5 ∨ gpr = 11#5)
    (read : (rX_bits (.Regidx gpr)).run s = .ok value s) :
    value = if gpr = 10#5 then Discv5.Model.ByteEqual.RISCV64.left s
      else Discv5.Model.ByteEqual.RISCV64.right s := by
  rcases role with rfl | rfl
  all_goals simp only [show (11#5 : BitVec 5) ≠ 10#5 by decide, if_true, if_false,
    Discv5.Model.ByteEqual.RISCV64.left, Discv5.Model.ByteEqual.RISCV64.right]
  · apply read_value (slot := s.regs.get? .x10) read
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
    rw [read_result .x10 s]
    cases s.regs.get? .x10 <;> rfl
  · apply read_value (slot := s.regs.get? .x11) read
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
    rw [read_result .x11 s]
    cases s.regs.get? .x11 <;> rfl

theorem find_scalar {p : Placement} {initial s t : Machine} {base pc : Address} (site : Site)
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (granted : Granted p initial base (Discv5.SessionFind.RISCV64.observed s pc site))
    (alignment : AlignedWords [Discv5.SessionFind.RISCV64.observed s pc site])
    (valid : findAllowed site.scalar = true)
    (run : (Discv5.SessionFind.RISCV64.executeScalar site.scalar).run s = .ok (.Retire_Success ()) t) :
    ObserveFrame p initial t ∧ ∀ phys value, Peer p initial base phys →
      (Discv5.SessionFind.RISCV64.executeScalar site.scalar).run (patchRAM s phys value) =
        .ok (.Retire_Success ()) (patchRAM t phys value) := by
  generalize instructionEq : site.scalar = scalar at valid run ⊢
  unfold findAllowed at valid
  split at valid
  · rename_i imm ptr dst
    have allowed := Bool.and_eq_true_iff.mp valid
    have role : ptr = 2#5 ∨ ptr = 19#5 ∨ ptr = 26#5 := by
      simpa only [Bool.or_eq_true_iff, beq_iff_eq, or_assoc] using allowed.1
    obtain ⟨origin, pointer⟩ := load_pointer imm (.Regidx ptr) (.Regidx dst) false 8 (.inr rfl) run
    have origins := caller_base_value role pointer
    have event : (Discv5.SessionFind.RISCV64.observed s pc site).read = some (origin + imm.signExtend 64, 8) := by
      rcases role with rfl | rfl | rfl <;>
        simp only [Discv5.SessionFind.RISCV64.observed, Discv5.SessionFind.RISCV64.observe,
          Discv5.SessionFind.RISCV64.effectiveAddress, instructionEq, origins, if_true, if_false,
          show (19#5 : BitVec 5) ≠ 2#5 by decide, show (26#5 : BitVec 5) ≠ 2#5 by decide]
      all_goals rfl
    exact load_from_pointer entry frame (.Regidx ptr) dst imm false 8 pointer
      (fun i hi => (granted.2.1 _ _ event i hi).1) (.inr rfl)
      (fun _ => alignment _ (List.mem_singleton_self _) _ (.inl event)) allowed.2 run
  · rename_i imm reg
    obtain ⟨⟨data, dataRead⟩, ⟨origin, pointer⟩⟩ := store_pointers imm reg (.Regidx 2) run
    have origins := caller_base_value (.inl rfl) pointer
    have event : (Discv5.SessionFind.RISCV64.observed s pc site).write = some (origin + imm.signExtend 64, 8) := by
      simp only [Discv5.SessionFind.RISCV64.observed, Discv5.SessionFind.RISCV64.observe,
        Discv5.SessionFind.RISCV64.effectiveAddress, instructionEq, origins, if_true]
      rfl
    exact store_from_pointers entry frame reg (.Regidx 2) imm pointer dataRead
      (fun i hi => (granted.2.2 _ _ event i hi).1)
      (alignment _ (List.mem_singleton_self _) _ (.inr event)) run
  · exact scalar_allowed entry valid s _ t frame run

theorem compare_scalar {p : Placement} {initial s t : Machine} {base compareBase : Address}
    (site : Discv5.LoadBE.RISCV64.Site)
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (granted : Granted p initial base (Discv5.SessionFind.RISCV64.childAccess
      (Discv5.Model.ByteEqual.RISCV64.observe compareBase site s)))
    (valid : compareAllowed site.scalar = true)
    (run : (Discv5.Model.ByteEqual.RISCV64.executeScalar site.scalar).run s = .ok (.Retire_Success ()) t) :
    ObserveFrame p initial t ∧ ∀ phys value, Peer p initial base phys →
      (Discv5.Model.ByteEqual.RISCV64.executeScalar site.scalar).run (patchRAM s phys value) =
        .ok (.Retire_Success ()) (patchRAM t phys value) := by
  generalize instructionEq : site.scalar = scalar at valid run ⊢
  unfold compareAllowed at valid
  split at valid
  · rename_i ptr dst
    have allowed := Bool.and_eq_true_iff.mp valid
    have role : ptr = 10#5 ∨ ptr = 11#5 := by
      simpa only [Bool.or_eq_true_iff, beq_iff_eq] using allowed.1
    obtain ⟨origin, pointer⟩ := load_pointer 0 (.Regidx ptr) (.Regidx dst) true 1 (.inl rfl) run
    have origins := compare_base_value role pointer
    have event : (Discv5.SessionFind.RISCV64.childAccess
        (Discv5.Model.ByteEqual.RISCV64.observe compareBase site s)).read = some (origin + (0 : BitVec 12).signExtend 64, 1) := by
      rcases role with rfl | rfl <;>
        simp only [Discv5.SessionFind.RISCV64.childAccess, Discv5.Model.ByteEqual.RISCV64.observe,
          Discv5.Model.ByteEqual.RISCV64.observationAt, instructionEq, origins, if_true, if_false,
          show (11#5 : BitVec 5) ≠ 10#5 by decide, Option.map_some, show (0 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      all_goals rfl
    exact load_from_pointer entry frame (.Regidx ptr) dst 0 true 1 pointer
      (fun i hi => (granted.2.1 _ _ event i hi).1) (.inl rfl)
      (fun h => (by decide : 1 ≠ 8) h |>.elim) allowed.2 run
  · contradiction
  · rename_i notLoad notUpper
    have same := compare_scalar_agrees valid (fun imm dst op eq => notUpper _ eq)
    rw [same] at run ⊢
    exact scalar_allowed entry valid s _ t frame run

end Discv5.SessionPut.RISCV64
