import Proofs.Discv5ActionRISCV64Data

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

inductive Gpr where
  | zero | x2 | x5 | x6 | x9 | x10 | x11 | x12 | x18 | x19 | x20 | x26
  deriving DecidableEq

def Gpr.number : Gpr → BitVec 5
  | .zero => 0
  | .x2 => 2
  | .x5 => 5
  | .x6 => 6
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x26 => 26

def Gpr.read (s : Machine) : Gpr → Option Address
  | .zero => some 0
  | .x2 => s.regs.get? .x2
  | .x5 => s.regs.get? .x5
  | .x6 => s.regs.get? .x6
  | .x9 => s.regs.get? .x9
  | .x10 => s.regs.get? .x10
  | .x11 => s.regs.get? .x11
  | .x12 => s.regs.get? .x12
  | .x18 => s.regs.get? .x18
  | .x19 => s.regs.get? .x19
  | .x20 => s.regs.get? .x20
  | .x26 => s.regs.get? .x26

def Gpr.write (s : Machine) : Gpr → Address → Machine
  | .zero, _ => s
  | .x2, val => put s .x2 val
  | .x5, val => put s .x5 val
  | .x6, val => put s .x6 val
  | .x9, val => put s .x9 val
  | .x10, val => put s .x10 val
  | .x11, val => put s .x11 val
  | .x12, val => put s .x12 val
  | .x18, val => put s .x18 val
  | .x19, val => put s .x19 val
  | .x20, val => put s .x20 val
  | .x26, val => put s .x26 val

theorem Gpr.run_read (s : Machine) (g : Gpr) (value : Address) (known : g.read s = some value) :
    (rX_bits (.Regidx g.number)).run s = .ok value s := by
  cases g with
  | zero =>
    have h : 0#64 = value := Option.some.inj known
    subst value
    rfl
  | x2 =>
    have h : s.regs.get? .x2 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x2 value h]
  | x5 =>
    have h : s.regs.get? .x5 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x5 value h]
  | x6 =>
    have h : s.regs.get? .x6 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x6 value h]
  | x9 =>
    have h : s.regs.get? .x9 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x9 value h]
  | x10 =>
    have h : s.regs.get? .x10 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x10 value h]
  | x11 =>
    have h : s.regs.get? .x11 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x11 value h]
  | x12 =>
    have h : s.regs.get? .x12 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x12 value h]
  | x18 =>
    have h : s.regs.get? .x18 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x18 value h]
  | x19 =>
    have h : s.regs.get? .x19 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x19 value h]
  | x20 =>
    have h : s.regs.get? .x20 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x20 value h]
  | x26 =>
    have h : s.regs.get? .x26 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x26 value h]


theorem Gpr.run_write (s : Machine) (g : Gpr) (v : Address) :
    (wX_bits (.Regidx g.number) v).run s = .ok () (g.write s v) := by
  cases g <;> rfl

theorem Frame.writeGpr {p : Placement} {s t : Machine} (frame : Frame p s t)
    (g : Gpr) (v : Address) (modifiable : g ≠ .x12) : Frame p s (g.write t v) := by
  cases g
  · exact frame
  · exact frame.put .x2 v (by decide)
  · exact frame.put .x5 v (by decide)
  · exact frame.put .x6 v (by decide)
  · exact frame.put .x9 v (by decide)
  · exact frame.put .x10 v (by decide)
  · exact frame.put .x11 v (by decide)
  · exact (modifiable rfl).elim
  · exact frame.put .x18 v (by decide)
  · exact frame.put .x19 v (by decide)
  · exact frame.put .x20 v (by decide)
  · exact frame.put .x26 v (by decide)


theorem add_word {u : Machine} (src1 src2 dst : Gpr) (a b : Address)
    (first : src1.read u = some a) (second : src2.read u = some b) :
    (Discv5.Bucket.RISCV64.executeScalar (.RTYPE (.Regidx src2.number, .Regidx src1.number, .Regidx dst.number, .ADD))).run u =
      .ok (.Retire_Success ()) (dst.write u (a + b)) := by
  have read1 := Gpr.run_read u src1 a first
  have read2 := Gpr.run_read u src2 b second
  simp only [Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
    execute_RTYPE, run_bind, run_pure, read1, read2, Gpr.run_write, RETIRE_SUCCESS]

theorem sub_word {u : Machine} (src1 src2 dst : Gpr) (a b : Address)
    (first : src1.read u = some a) (second : src2.read u = some b) :
    (Discv5.Bucket.RISCV64.executeScalar (.RTYPE (.Regidx src2.number, .Regidx src1.number, .Regidx dst.number, .SUB))).run u =
      .ok (.Retire_Success ()) (dst.write u (a - b)) := by
  have read1 := Gpr.run_read u src1 a first
  have read2 := Gpr.run_read u src2 b second
  simp only [Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
    execute_RTYPE, run_bind, run_pure, read1, read2, Gpr.run_write, RETIRE_SUCCESS]

theorem branch_word {u : Machine} (imm : BitVec 13) (base a b : Address) (lhs rhs : Gpr)
    (pc : u.regs.get? .PC = some base) (left : lhs.read u = some a) (right : rhs.read u = some b)
    (alignment : Sail.BitVec.access (base + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run u = .ok true u) :
    (Discv5.Bucket.RISCV64.executeScalar (.BTYPE (imm, .Regidx rhs.number, .Regidx lhs.number, .BLTU))).run u =
      .ok (.Retire_Success ()) (if a.toNat < b.toNat then put u .nextPC (base + imm.signExtend 64) else u) := by
  have read1 := Gpr.run_read u lhs a left
  have read2 := Gpr.run_read u rhs b right
  have align' : Sail.BitVec.access (base + sign_extend (m := 64) imm) 0 = 0#1 := alignment
  have jump := permit_jump u _ align' compressed
  by_cases take : a.toNat < b.toNat <;>
    simp [Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar, execute_BTYPE,
      run_bind, run_pure, run_read u .PC base pc, read1, read2, RETIRE_SUCCESS, zopz0zI_u,
      Sail.BitVec.toNatInt, BitVec.ult, take, jump]
  rfl

end Discv5.Action.RISCV64
