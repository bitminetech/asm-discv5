import ImportedProofs.Discv5ENRDecode.RISCV64.BasicPath

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {linked : LinkedImage} {s : CPU}

theorem scalar_step (n : Nat) (op : Op) (s : CPU) :
    (LocalOp.scalar n op).step s = (⟨op,n⟩ : Instruction).step s := rfl

theorem scalar_data (n : Nat) (op : Op) (s : CPU) :
    (LocalOp.scalar n op).operands s = op.accesses s := by cases op <;> rfl

theorem scalar_aligned (n : Nat) (op : Op) (s : CPU) :
    (LocalOp.scalar n op).halfRead s := trivial

theorem scalar_width (n : Nat) (op : Op) : (LocalOp.scalar n op).width = n := rfl

def Block.out (b : Block) (linked : LinkedImage) (s : CPU) := runCode s (b.code linked)

def Block.trace (b : Block) (linked : LinkedImage) (s : CPU) := codeEvents s (b.code linked)

structure Executed (linked : LinkedImage) (s : CPU) (b : Block) (t : CPU) : Prop where
  run : LocalRun linked s (b.code linked).length (b.trace linked s) t
  loaded : Resident linked t

theorem execute_block (b : Block) (image : Resident linked s) (ready : Enabled linked s (b.code linked)) :
    Executed linked s b (b.out linked s) :=
  ⟨(b.replay image ready).1, (b.replay image ready).2⟩

def frameBase (s : CPU) := s.reg 2 - 128#64

def entered (s : CPU) := (s.advance 2).put 2 (frameBase s)

theorem enter (h : Resident linked s) (pc : s.pc = linkedAddress linked) :
    Executed linked s .at0 (entered s) := by
  have ready : Enabled linked s (Block.at0.code linked) := by
    simp [Block.code, Enabled, scalar_aligned, scalar_data, Op.accesses, pc]
  have step : Block.at0.out linked s = entered s := by
    simp [Block.out, Block.code, runCode, scalar_step, Instruction.step, entered, frameBase,
      BitVec.sub_eq_add_neg]
  rw [← step]
  exact execute_block _ h ready

theorem write64_preserves_write (m : Memory) (p value a : Addr) (n : Nat) :
    (m.write64 p value).canWrite a n = m.canWrite a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm] at ih ⊢
    rw [ih]
    simp [Arm64.Memory.write64]

end Discv5.ENRDecode.RISCV64
