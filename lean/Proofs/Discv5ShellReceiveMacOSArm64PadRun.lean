import Proofs.Discv5ShellReceiveMacOSArm64Output

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

def paddingPath : Nat → List Instr
  | 0 => paddingInstructions.take 2
  | n + 1 => paddingInstructions ++ paddingPath n

theorem padding_path_length (n : Nat) : (paddingPath n).length = 4 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [paddingPath, List.length_append, ih]
    change 4 + (4 * n + 2) = 4 * (n + 1) + 2
    omega

private def afterCompare (s : State) : State := padProgram.evalInst paddingInstructions[1]!
  (padProgram.evalInst paddingInstructions[0]! s)

theorem padding_execution (s : State) (n : Nat)
    (ordered : (s.readReg64 (.gpr 11)).toNat = (s.readReg64 (.gpr 10)).toNat + n)
    (grant : ∀ i < n, s.mem.canWrite (s.readReg64 (.gpr 10) + BitVec.ofNat 64 i) 1 = true) :
    let t := (paddingPath n).foldl (fun t i => padProgram.evalInst i t) s
    t.pc = s.pc + 48 ∧ t.readReg64 (.gpr 10) = s.readReg64 (.gpr 11) ∧
      t.mem = s.mem.writeBytes (s.readReg64 (.gpr 10)) (List.replicate n 0) ∧
      t.sp = s.sp ∧ t.status = s.status := by
  induction n generalizing s with
  | zero =>
    have equal : s.readReg64 (.gpr 11) = s.readReg64 (.gpr 10) :=
      BitVec.eq_of_toNat_eq (by simpa using ordered)
    have branch := padding_comparison s
    rw [if_pos (by rw [equal]; exact Nat.le_refl _)] at branch
    change (afterCompare s).pc = _ ∧ (afterCompare s).readReg64 (.gpr 10) = _ ∧
      (afterCompare s).mem = _ ∧ (afterCompare s).sp = _ ∧ (afterCompare s).status = _
    change afterCompare s = _ at branch
    rw [branch]
    exact ⟨rfl, equal.symm, rfl, rfl, rfl⟩
  | succ n ih =>
    have future : (s.readReg64 (.gpr 10)).toNat < (s.readReg64 (.gpr 11)).toNat := by omega
    have branch := padding_comparison s
    rw [if_neg (show ¬(s.readReg64 (.gpr 11)).toNat ≤ (s.readReg64 (.gpr 10)).toNat by omega)] at branch
    let compared := (comparison s).setPC (s.pc + 8)
    have branchEq : afterCompare s = compared := branch
    have byteGrant : compared.mem.canWrite (compared.readReg64 (.gpr 10)) 1 = true := by
      have h := grant 0 (by omega)
      change s.mem.canWrite (s.readReg64 (.gpr 10) + 0#64) 1 = true at h
      rwa [BitVec.add_zero] at h
    have proceed := padding_store_and_back compared byteGrant
    let advanced := (paddingWrite compared).setPC s.pc
    have pcBack : compared.pc - 8 = s.pc := by
      change s.pc + 8#64 - 8#64 = _
      exact BitVec.add_sub_cancel _ _
    rw [pcBack] at proceed
    have next10 : advanced.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) + 1 := rfl
    have next11 : advanced.readReg64 (.gpr 11) = s.readReg64 (.gpr 11) := rfl
    have nextMem : advanced.mem = s.mem.write8 (s.readReg64 (.gpr 10)) 0 := rfl
    have nextNatural : (advanced.readReg64 (.gpr 10)).toNat =
        (s.readReg64 (.gpr 10)).toNat + 1 := by
      rw [next10, BitVec.toNat_add]
      have maximum := (s.readReg64 (.gpr 11)).isLt
      change ((s.readReg64 (.gpr 10)).toNat + 1) % 2^64 = _
      rw [Nat.mod_eq_of_lt (by omega)]
    have loopGrant (j : Nat) (fits : j < n) :
        advanced.mem.canWrite (advanced.readReg64 (.gpr 10) + BitVec.ofNat 64 j) 1 = true := by
      have granted := grant (j + 1) (by omega)
      rw [nextMem, next10, BitVec.add_assoc]
      change (s.mem.write8 (s.readReg64 (.gpr 10)) 0).canWrite
        (s.readReg64 (.gpr 10) + (BitVec.ofNat 64 1 + BitVec.ofNat 64 j)) 1 = true
      rw [← BitVec.ofNat_add, Nat.add_comm 1 j]
      exact (patch_allPerm _ _ _ _ _ _).trans granted
    have nextOrder : (advanced.readReg64 (.gpr 11)).toNat = (advanced.readReg64 (.gpr 10)).toNat + n := by
      rw [next11, nextNatural]
      omega
    have tail := ih advanced nextOrder loopGrant
    simp only [paddingPath, List.foldl_append]
    have round :
        paddingInstructions.foldl (fun t i => padProgram.evalInst i t) s = advanced := by
      change padProgram.evalInst paddingInstructions[3]!
        (padProgram.evalInst paddingInstructions[2]! (afterCompare s)) = advanced
      rw [branchEq, proceed]
    rw [round]
    exact tail

end Discv5.ShellReceive.MacOS.ARM64
