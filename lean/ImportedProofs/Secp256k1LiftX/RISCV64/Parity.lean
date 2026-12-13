import ImportedProofs.Secp256k1LiftX.RISCV64.Linked

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.P256.ModPow.RISCV64 (run load)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def parityPrefix : List Op :=
  [load 5 2 96 2, scalar (.xor 5 5 19) 4, scalar (.andi 5 5 1#64) 4]

def parityBranch : Op := scalar (.branch .eq 5 0 24#64) 4
def parityCode : List Op := parityPrefix ++ [parityBranch]

set_option maxRecDepth 12000 in
theorem parity_code_checked (base : Addr) : checkFragment (images base) .lift 0x24c parityCode = true := by
  change checkFragment (images 0) .lift 0x24c parityCode = true
  decide +kernel

def matchingParity (s : CPU) : Prop :=
  (s.mem.read64 (s.reg 2 + 96#64)).getLsbD 0 = (s.reg 19).getLsbD 0

instance (s : CPU) : Decidable (matchingParity s) := inferInstanceAs (Decidable (_ = _))

structure ParityPrefix (s t : CPU) : Prop where
  flag : t.reg 5 = ((s.mem.read64 (s.reg 2 + 96#64) ^^^ s.reg 19) &&& 1#64)
  pc : t.pc = s.pc + 10#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 9 = s.reg 9
  modulus : t.reg 27 = s.reg 27
  status : t.reg 10 = s.reg 10

set_option linter.unusedSimpArgs false in
theorem parity_prefix (s : CPU) : ParityPrefix s (run parityPrefix s) := by
  constructor <;> simp (config := {decide := true}) [parityPrefix, run, load, Op.step, scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put, BitVec.add_assoc]

private theorem parity_branch (s : CPU) :
    parityBranch.step s = s.advance (if s.reg 5 = 0#64 then 24 else 4) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases mask : s.reg 5#5 = 0#64 <;>
    simp [parityBranch, Op.step, scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.advance, zero, mask]

private theorem flag_zero (s : CPU) :
    (run parityPrefix s).reg 5 = 0#64 ↔ matchingParity s := by
  rw [(parity_prefix s).flag, BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_xor]
  unfold matchingParity
  cases (s.mem.read64 (s.reg 2 + 96#64)).getLsbD 0 <;> cases (s.reg 19).getLsbD 0 <;> decide

theorem parity_gate (s : CPU) :
    let t := run parityCode s
    t.pc = s.pc + (if matchingParity s then 34#64 else 14#64) ∧
      t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧
      t.reg 27 = s.reg 27 ∧ t.reg 10 = s.reg 10 := by
  dsimp only
  have exec : run parityCode s = parityBranch.step (run parityPrefix s) := by
    simp [parityCode, run, List.foldl_append]
  rw [exec, parity_branch]
  have pre := parity_prefix s
  refine ⟨?_, pre.memory, pre.stack, pre.output, pre.modulus, pre.status⟩
  change (run parityPrefix s).pc + _ = _
  rw [pre.pc]
  by_cases matching : matchingParity s
  · rw [if_pos ((flag_zero _).2 matching), if_pos matching, BitVec.add_assoc]
    rfl
  · have nonzero : (run parityPrefix s).reg 5 ≠ 0#64 := fun h => matching ((flag_zero _).1 h)
    rw [if_neg nonzero, if_neg matching, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1LiftX.RISCV64
