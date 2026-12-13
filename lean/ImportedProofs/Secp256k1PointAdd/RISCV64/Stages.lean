import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Proofs.X25519Invert.RISCV64ExponentTable

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.P256.ModPow.RISCV64 (move)
open Crypto.AES128CTR.RISCV64 (aesCall aes_call_effect)

def frameAddress (dst : Reg) (slot : Slot) : Op :=
  if slot.offset = 0 then move dst 2 else scalar (.addi dst 2 (BitVec.ofNat 64 slot.offset)) 2

def operandAddress (dst : Reg) : Operand → Op
  | .localSlot slot => frameAddress dst slot
  | .b3 => move dst 26

def arguments (stage : Stage) : List Op :=
  [frameAddress 10 stage.result, operandAddress 11 stage.left,
   operandAddress 12 stage.right, move 13 27]

def branch (stage : Stage) (offset : Nat) : Op :=
  .core (aesCall (BitVec.ofNat 64 (childOffset stage.operation - offset)))

def stageSites : List (Stage × Nat) := stages.zip (calls.map Prod.fst)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem body_stages :
    stageSites.flatMap (fun (stage, offset) => arguments stage ++ [branch stage offset]) = body := by
  decide +kernel

def operandPointer (s : CPU) : Operand → Addr
  | .localSlot slot => s.reg 2 + BitVec.ofNat 64 slot.offset
  | .b3 => s.reg 26

structure Prepared (stage : Stage) (s t : CPU) : Prop where
  pc : t.pc = s.pc + 8#64
  output : t.reg 10 = s.reg 2 + BitVec.ofNat 64 stage.result.offset
  left : t.reg 11 = operandPointer s stage.left
  right : t.reg 12 = operandPointer s stage.right
  modulus : t.reg 13 = s.reg 27
  memory : t.mem = s.mem
  retained : ∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → t.reg r = s.reg r

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem arguments_effect (stage : Stage) (s : CPU) :
    Prepared stage s (execute (arguments stage) s) := by
  rcases stage with ⟨_, result, left, right⟩
  cases left <;> cases right <;> constructor
  all_goals try
    intro r a0 a1 a2 a3
    have apart (q : Reg) (h : r ≠ q) : q.toNat ≠ r.toNat :=
      fun eq => h (BitVec.eq_of_toNat_eq eq.symm)
    have n10 := apart 10 a0
    have n11 := apart 11 a1
    have n12 := apart 12 a2
    have n13 := apart 13 a3
    change 10 ≠ r.toNat at n10
    change 11 ≠ r.toNat at n11
    change 12 ≠ r.toNat at n12
    change 13 ≠ r.toNat at n13
  all_goals
    simp (config := {decide := true}) [arguments, operandAddress, operandPointer, frameAddress,
      execute, move, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.reg, CPU.put, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_zero, BitVec.add_assoc, *]
  all_goals split_ifs <;> simp_all [BitVec.add_assoc]

end Discv5.Imported.Secp256k1PointAdd.RISCV64
