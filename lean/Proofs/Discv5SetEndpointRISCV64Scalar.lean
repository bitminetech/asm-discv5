import Proofs.Discv5SetEndpointRISCV64Spills

namespace Discv5.SetEndpoint.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

inductive Gpr where
  | zero | x5 | x6 | x7 | x22 | x23 | x24 | x28 | x29 | x30 | x31 | x9 | x10 | x11 | x12 | x17 | x18 | x19 | x20 | x21 | x26 | x13 | x14
  deriving DecidableEq

def Gpr.number : Gpr → BitVec 5
  | .zero => 0
  | .x6 => 6
  | .x7 => 7
  | .x22 => 22
  | .x23 => 23
  | .x24 => 24
  | .x28 => 28
  | .x29 => 29
  | .x30 => 30
  | .x31 => 31
  | .x5 => 5
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x17 => 17
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x21 => 21
  | .x26 => 26
  | .x13 => 13
  | .x14 => 14

def Gpr.read (s : Machine) : Gpr → Option Address
  | .zero => some 0
  | .x6 => s.regs.get? .x6
  | .x7 => s.regs.get? .x7
  | .x22 => s.regs.get? .x22
  | .x23 => s.regs.get? .x23
  | .x24 => s.regs.get? .x24
  | .x28 => s.regs.get? .x28
  | .x29 => s.regs.get? .x29
  | .x30 => s.regs.get? .x30
  | .x31 => s.regs.get? .x31
  | .x5 => s.regs.get? .x5
  | .x9 => s.regs.get? .x9
  | .x10 => s.regs.get? .x10
  | .x11 => s.regs.get? .x11
  | .x12 => s.regs.get? .x12
  | .x17 => s.regs.get? .x17
  | .x18 => s.regs.get? .x18
  | .x19 => s.regs.get? .x19
  | .x20 => s.regs.get? .x20
  | .x21 => s.regs.get? .x21
  | .x26 => s.regs.get? .x26
  | .x13 => s.regs.get? .x13
  | .x14 => s.regs.get? .x14

def Gpr.write (s : Machine) : Gpr → Address → Machine
  | .zero, _ => s
  | .x6, val => put s .x6 val
  | .x7, val => put s .x7 val
  | .x22, val => put s .x22 val
  | .x23, val => put s .x23 val
  | .x24, val => put s .x24 val
  | .x28, val => put s .x28 val
  | .x29, val => put s .x29 val
  | .x30, val => put s .x30 val
  | .x31, val => put s .x31 val
  | .x5, val => put s .x5 val
  | .x9, val => put s .x9 val
  | .x10, val => put s .x10 val
  | .x11, val => put s .x11 val
  | .x12, val => put s .x12 val
  | .x17, val => put s .x17 val
  | .x18, val => put s .x18 val
  | .x19, val => put s .x19 val
  | .x20, val => put s .x20 val
  | .x21, val => put s .x21 val
  | .x26, val => put s .x26 val
  | .x13, val => put s .x13 val
  | .x14, val => put s .x14 val

theorem Gpr.run_read (s : Machine) (g : Gpr) (value : Address) (known : g.read s = some value) :
    (rX_bits (.Regidx g.number)).run s = .ok value s := by
  cases g with
  | zero =>
    have h : 0#64 = value := Option.some.inj known
    subst value
    rfl
  | x6 =>
    have h : s.regs.get? .x6 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x6 value h]
  | x7 =>
    have h : s.regs.get? .x7 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x7 value h]
  | x22 =>
    have h : s.regs.get? .x22 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x22 value h]
  | x23 =>
    have h : s.regs.get? .x23 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x23 value h]
  | x24 =>
    have h : s.regs.get? .x24 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x24 value h]
  | x28 =>
    have h : s.regs.get? .x28 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x28 value h]
  | x29 =>
    have h : s.regs.get? .x29 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x29 value h]
  | x30 =>
    have h : s.regs.get? .x30 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x30 value h]
  | x31 =>
    have h : s.regs.get? .x31 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x31 value h]
  | x5 =>
    have h : s.regs.get? .x5 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x5 value h]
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
  | x17 =>
    have h : s.regs.get? .x17 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x17 value h]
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
  | x21 =>
    have h : s.regs.get? .x21 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x21 value h]
  | x26 =>
    have h : s.regs.get? .x26 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x26 value h]

  | x13 =>
    have h : s.regs.get? .x13 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x13 value h]
  | x14 =>
    have h : s.regs.get? .x14 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x14 value h]

theorem Gpr.run_write (s : Machine) (g : Gpr) (v : Address) :
    (wX_bits (.Regidx g.number) v).run s = .ok () (g.write s v) := by
  cases g <;> rfl

theorem Frame.writeGpr {p : Placement} {s t : Machine} (frame : Frame p s t)
    (g : Gpr) (v : Address) : Frame p s (g.write t v) := by
  cases g
  · exact frame
  · exact frame.put .x5 v (by decide)
  · exact frame.put .x6 v (by decide)
  · exact frame.put .x7 v (by decide)
  · exact frame.put .x22 v (by decide)
  · exact frame.put .x23 v (by decide)
  · exact frame.put .x24 v (by decide)
  · exact frame.put .x28 v (by decide)
  · exact frame.put .x29 v (by decide)
  · exact frame.put .x30 v (by decide)
  · exact frame.put .x31 v (by decide)
  · exact frame.put .x9 v (by decide)
  · exact frame.put .x10 v (by decide)
  · exact frame.put .x11 v (by decide)
  · exact frame.put .x12 v (by decide)
  · exact frame.put .x17 v (by decide)
  · exact frame.put .x18 v (by decide)
  · exact frame.put .x19 v (by decide)
  · exact frame.put .x20 v (by decide)
  · exact frame.put .x21 v (by decide)
  · exact frame.put .x26 v (by decide)
  · exact frame.put .x13 v (by decide)
  · exact frame.put .x14 v (by decide)

structure Cursor (p : Placement) (initial : Machine) (base : Address) (i : SiteIndex)
    (current : Machine) : Prop where
  frame : Frame p initial current
  pc : current.regs.get? .PC = some (sitePC base i)
  stack : current.regs.get? .x2 = some (localStack initial).base

def writeAdvance (base : Address) (i : SiteIndex) (s : Machine) (g : Gpr) (v next : Address) : Machine :=
  put (g.write (prepared base i s) v) .PC next

theorem SavedPresent.writeAdvance {s : Machine} (h : SavedPresent s)
    (base : Address) (i : SiteIndex) (g : Gpr) (v next : Address) :
    SavedPresent (writeAdvance base i s g v next) := by
  unfold Discv5.SetEndpoint.RISCV64.writeAdvance prepared
  cases g <;> simp only [Gpr.write]
  · exact (h.put .nextPC _).put .PC _
  · exact ((h.put .nextPC _).put .x5 _).put .PC _
  · exact ((h.put .nextPC _).put .x6 _).put .PC _
  · exact ((h.put .nextPC _).put .x7 _).put .PC _
  · exact ((h.put .nextPC _).put .x22 _).put .PC _
  · exact ((h.put .nextPC _).put .x23 _).put .PC _
  · exact ((h.put .nextPC _).put .x24 _).put .PC _
  · exact ((h.put .nextPC _).put .x28 _).put .PC _
  · exact ((h.put .nextPC _).put .x29 _).put .PC _
  · exact ((h.put .nextPC _).put .x30 _).put .PC _
  · exact ((h.put .nextPC _).put .x31 _).put .PC _
  · exact ((h.put .nextPC _).put .x9 _).put .PC _
  · exact ((h.put .nextPC _).put .x10 _).put .PC _
  · exact ((h.put .nextPC _).put .x11 _).put .PC _
  · exact ((h.put .nextPC _).put .x12 _).put .PC _
  · exact ((h.put .nextPC _).put .x17 _).put .PC _
  · exact ((h.put .nextPC _).put .x18 _).put .PC _
  · exact ((h.put .nextPC _).put .x19 _).put .PC _
  · exact ((h.put .nextPC _).put .x20 _).put .PC _
  · exact ((h.put .nextPC _).put .x21 _).put .PC _
  · exact ((h.put .nextPC _).put .x26 _).put .PC _
  · exact ((h.put .nextPC _).put .x13 _).put .PC _
  · exact ((h.put .nextPC _).put .x14 _).put .PC _

theorem Cursor.writeAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (g : Gpr) (v : Address)
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (g.write (prepared base i s) v))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s g v (sitePC base j)
    Replay p base (link initial) s [.caller (observation s base i)] t ∧ Cursor p initial base j t := by
  have following : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]
  have npc : (g.write (prepared base i s) v).regs.get? .nextPC = some (sitePC base j) := by
    cases g <;> simp (config := {decide := true}) only [Gpr.write, prepared, fallPC, read_put_other, read_put, following]
  have startFrame : Frame p initial (prepared base i s) :=
    c.frame.put .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) (by decide)
  have frame := (startFrame.writeGpr g v).put .PC (sitePC base j) (by decide)
  have run := retire_at i entry c.frame c.pc effect npc
  refine ⟨run, ⟨frame, read_put _ _ _, ?_⟩⟩
  · cases g <;> simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, c.stack]

theorem Cursor.addAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst src : Gpr) (val : Address)
    (imm : BitVec 12) (known : src.read (prepared base i s) = some val)
    (opcode : (siteAt i).scalar = .ITYPE (imm, .Regidx src.number, .Regidx dst.number, .ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst (val + imm.signExtend 64) (sitePC base j)
    Replay p base (link initial) s [.caller (observation s base i)] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ ?_ next
  · rw [opcode]
    exact Discv5.Bucket.RISCV64.add_immediate _ _ _ _ (src.run_read _ _ known) (dst.run_write _ _)

theorem Cursor.sumAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst lhs rhs : Gpr) (x y : Address)
    (knownX : lhs.read (prepared base i s) = some x) (knownY : rhs.read (prepared base i s) = some y)
    (opcode : (siteAt i).scalar = .RTYPE (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, .ADD))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst (x + y) (sitePC base j)
    Replay p base (link initial) s [.caller (observation s base i)] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ ?_ next
  · rw [opcode]
    simp only [executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar,
      Discv5.LogDistance.RISCV64.executeScalar, execute_RTYPE, run_bind, run_pure,
      lhs.run_read _ _ knownX, rhs.run_read _ _ knownY, dst.run_write _ _]
    rfl

theorem Cursor.orAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst lhs rhs : Gpr) (x y : Address)
    (knownX : lhs.read (prepared base i s) = some x) (knownY : rhs.read (prepared base i s) = some y)
    (opcode : (siteAt i).scalar = .RTYPE (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, .OR))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst (x ||| y) (sitePC base j)
    Replay p base (link initial) s [.caller (observation s base i)] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ ?_ next
  · rw [opcode]
    simp only [executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar,
      Discv5.LogDistance.RISCV64.executeScalar, execute_RTYPE, run_bind, run_pure,
      lhs.run_read _ _ knownX, rhs.run_read _ _ knownY, dst.run_write _ _]
    rfl

theorem Cursor.moveAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst src : Gpr) (value : Address)
    (known : src.read (prepared base i s) = some value)
    (opcode : (siteAt i).scalar = .RTYPE (.Regidx src.number, .Regidx 0, .Regidx dst.number, .ADD))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst value (sitePC base j)
    Replay p base (link initial) s [.caller (observation s base i)] t ∧ Cursor p initial base j t := by
  have run := c.sumAt entry dst .zero src 0#64 value rfl known opcode next
  dsimp only at run
  rw [BitVec.zero_add] at run
  exact run

theorem Cursor.auipcAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst : Gpr) (imm : BitVec 20)
    (opcode : (siteAt i).scalar = .UTYPE (imm, .Regidx dst.number, .AUIPC))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst (sitePC base i + (imm ++ 0#12).signExtend 64) (sitePC base j)
    Replay p base (link initial) s [.caller (observation s base i)] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ ?_ next
  rw [opcode]
  have pc : (prepared base i s).regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans c.pc
  simp only [executeScalar, execute_UTYPE, get_arch_pc, run_read _ .PC _ pc, run_bind, run_pure,
    show sign_extend (m := 64) (imm +++ 0#12) = (imm ++ 0#12).signExtend 64 from rfl,
    dst.run_write _ _]
  rfl

end Discv5.SetEndpoint.RISCV64
