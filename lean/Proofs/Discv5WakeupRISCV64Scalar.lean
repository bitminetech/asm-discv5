import Proofs.Discv5WakeupRISCV64Execute

namespace Discv5.Wakeup.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

inductive Gpr where
  | zero | ra | sp | t1 | t2 | s0 | s1 | a0 | a1 | a2 | a3 | a4 | a7 | s10
  deriving DecidableEq

def Gpr.number : Gpr → BitVec 5
  | .zero => 0 | .ra => 1 | .sp => 2 | .t1 => 6 | .t2 => 7 | .s0 => 8 | .s1 => 9
  | .a0 => 10 | .a1 => 11 | .a2 => 12 | .a3 => 13 | .a4 => 14 | .a7 => 17 | .s10 => 26

def Gpr.read (s : Machine) : Gpr → Option Address
  | .zero => some 0
  | .ra => s.regs.get? .x1 | .sp => s.regs.get? .x2 | .t1 => s.regs.get? .x6 | .t2 => s.regs.get? .x7
  | .s0 => s.regs.get? .x8 | .s1 => s.regs.get? .x9 | .a0 => s.regs.get? .x10 | .a1 => s.regs.get? .x11
  | .a2 => s.regs.get? .x12 | .a3 => s.regs.get? .x13 | .a4 => s.regs.get? .x14
  | .a7 => s.regs.get? .x17 | .s10 => s.regs.get? .x26

def Gpr.write (s : Machine) : Gpr → Address → Machine
  | .zero, _ => s
  | .ra, v => put s .x1 v | .sp, v => put s .x2 v | .t1, v => put s .x6 v | .t2, v => put s .x7 v
  | .s0, v => put s .x8 v | .s1, v => put s .x9 v | .a0, v => put s .x10 v | .a1, v => put s .x11 v
  | .a2, v => put s .x12 v | .a3, v => put s .x13 v | .a4, v => put s .x14 v
  | .a7, v => put s .x17 v | .s10, v => put s .x26 v

set_option linter.unusedSimpArgs false in
theorem Gpr.run_read (s : Machine) (g : Gpr) (value : Address) (known : g.read s = some value) :
    (rX_bits (.Regidx g.number)).run s = .ok value s := by
  cases g <;> simp only [Gpr.number, Gpr.read] at *
  case zero => cases known; rfl
  case ra => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x1 value known]
  case sp => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x2 value known]
  case t1 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x6 value known]
  case t2 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x7 value known]
  case s0 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x8 value known]
  case s1 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x9 value known]
  case a0 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x10 value known]
  case a1 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x11 value known]
  case a2 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x12 value known]
  case a3 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x13 value known]
  case a4 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x14 value known]
  case a7 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x17 value known]
  case s10 => simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Discv5.RISCV64.LinuxRAM.run_read s .x26 value known]

theorem Gpr.run_write (s : Machine) (g : Gpr) (value : Address) :
    (wX_bits (.Regidx g.number) value).run s = .ok () (g.write s value) := by
  cases g <;> rfl

theorem Frame.writeGpr {p : Placement} {s t : Machine} (frame : Frame p s t)
    (g : Gpr) (value : Address) : Frame p s (g.write t value) := by
  cases g
  · exact frame
  · exact frame.put .x1 value (by decide)
  · exact frame.put .x2 value (by decide)
  · exact frame.put .x6 value (by decide)
  · exact frame.put .x7 value (by decide)
  · exact frame.put .x8 value (by decide)
  · exact frame.put .x9 value (by decide)
  · exact frame.put .x10 value (by decide)
  · exact frame.put .x11 value (by decide)
  · exact frame.put .x12 value (by decide)
  · exact frame.put .x13 value (by decide)
  · exact frame.put .x14 value (by decide)
  · exact frame.put .x17 value (by decide)
  · exact frame.put .x26 value (by decide)

def writeAdvance (base : Address) (i : Index) (s : Machine) (g : Gpr) (value next : Address) : Machine :=
  put (g.write (prepared base i s) value) .PC next

theorem Cursor.writeAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s) (dst : Gpr) (value address : Address)
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (dst.write (prepared base i s) value))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (observation : observed s (sitePC base i) (siteAt i) = event base i address) :
    let t := writeAdvance base i s dst value (sitePC base j)
    Replay base (link initial) s [event base i address] t ∧ Cursor p initial base j t := by
  have following := adjacent base i j next
  have npc : (dst.write (prepared base i s) value).regs.get? .nextPC = some (sitePC base j) := by
    cases dst <;> simp (config := {decide := true}) only [Gpr.write, prepared, read_put_other, read_put, following]
  have frame := ((cursor.frame.put .nextPC (fallthrough base i) (by decide)).writeGpr dst value).put
    .PC (sitePC base j) (by decide)
  have run := cursor.one entry effect _ npc
  rw [observation] at run
  exact ⟨run, frame, read_put _ _ _⟩

theorem Cursor.addAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s) (dst src : Gpr) (value : Address)
    (imm : BitVec 12) (known : src.read (prepared base i s) = some value)
    (opcode : (siteAt i).scalar = .ITYPE (imm, .Regidx src.number, .Regidx dst.number, .ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst (value + imm.signExtend 64) (sitePC base j)
    Replay base (link initial) s [event base i] t ∧ Cursor p initial base j t := by
  refine cursor.writeAt entry dst _ 0 ?_ next ?_
  · rw [opcode]
    exact Discv5.Bucket.RISCV64.add_immediate _ _ _ _ (src.run_read _ _ known) (dst.run_write _ _)
  · simp [observed, event, effectiveAddress, opcode]

inductive Binary where | add | sub | xor | and | sltu

def Binary.opcode : Binary → rop
  | .add => .ADD | .sub => .SUB | .xor => .XOR | .and => .AND | .sltu => .SLTU

def Binary.value (op : Binary) (x y : Address) : Address :=
  match op with
  | .add => x+y | .sub => x-y | .xor => x ^^^ y | .and => x &&& y
  | .sltu => if x.toNat < y.toNat then 1 else 0

private theorem lt_unsigned (a b : Address) : zopz0zI_u a b = decide (a.toNat < b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [zopz0zI_u, Sail.BitVec.toNatInt]

set_option linter.unusedSimpArgs false in
theorem run_binary (op : Binary) (s : Machine) (dst lhs rhs : Gpr) (x y : Address)
    (haveX : lhs.read s = some x) (haveY : rhs.read s = some y) :
    (executeScalar (.RTYPE (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, op.opcode))).run s =
      .ok (.Retire_Success ()) (dst.write s (op.value x y)) := by
  cases op <;>
    simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
      Binary.opcode, Binary.value, execute_RTYPE, run_bind, run_pure, lhs.run_read s x haveX,
      rhs.run_read s y haveY, dst.run_write, RETIRE_SUCCESS, lt_unsigned]
  by_cases lt : x.toNat < y.toNat
  · rw [if_pos lt, decide_eq_true lt]; rfl
  · rw [if_neg lt, decide_eq_false lt]; rfl

theorem Cursor.binaryAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s) (op : Binary)
    (dst lhs rhs : Gpr) (x y : Address)
    (haveX : lhs.read (prepared base i s) = some x) (haveY : rhs.read (prepared base i s) = some y)
    (opcode : (siteAt i).scalar = .RTYPE (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, op.opcode))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst (op.value x y) (sitePC base j)
    Replay base (link initial) s [event base i] t ∧ Cursor p initial base j t := by
  refine cursor.writeAt entry dst _ 0 ?_ next ?_
  · rw [opcode]
    exact run_binary op _ _ _ _ _ _ haveX haveY
  · simp [observed, event, effectiveAddress, opcode]

theorem Cursor.moveAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s) (dst src : Gpr) (value : Address)
    (known : src.read (prepared base i s) = some value)
    (opcode : (siteAt i).scalar = .RTYPE (.Regidx src.number, .Regidx 0, .Regidx dst.number, .ADD))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst value (sitePC base j)
    Replay base (link initial) s [event base i] t ∧ Cursor p initial base j t := by
  have run := cursor.binaryAt (j:=j) entry .add dst .zero src 0#64 value rfl known opcode next
  dsimp only [Binary.value] at run
  rw [BitVec.zero_add] at run
  exact run

theorem Cursor.upperAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s) (dst : Gpr) (imm : BitVec 20)
    (opcode : (siteAt i).scalar = .UTYPE (imm, .Regidx dst.number, .LUI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst ((imm ++ 0#12).signExtend 64) (sitePC base j)
    Replay base (link initial) s [event base i] t ∧ Cursor p initial base j t := by
  refine cursor.writeAt entry dst _ 0 ?_ next ?_
  · rw [opcode]
    simp only [executeScalar, execute_UTYPE, run_bind, run_pure,
      show sign_extend (m := 64) (imm +++ 0#12) = (imm ++ 0#12).signExtend 64 from rfl,
      dst.run_write _ _]
    rfl
  · simp [observed, event, effectiveAddress, opcode]

end Discv5.Wakeup.RISCV64
