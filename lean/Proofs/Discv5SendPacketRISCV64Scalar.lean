import Proofs.Discv5SendPacketRISCV64Prologue

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement Access observe)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

inductive Gpr where
  | zero | x9 | x10 | x11 | x12 | x17 | x18 | x19 | x20 | x26
  deriving DecidableEq

def Gpr.number : Gpr → BitVec 5
  | .zero => 0
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x17 => 17
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x26 => 26

def Gpr.read (s : Machine) : Gpr → Option Address
  | .zero => some 0
  | .x9 => s.regs.get? .x9
  | .x10 => s.regs.get? .x10
  | .x11 => s.regs.get? .x11
  | .x12 => s.regs.get? .x12
  | .x17 => s.regs.get? .x17
  | .x18 => s.regs.get? .x18
  | .x19 => s.regs.get? .x19
  | .x20 => s.regs.get? .x20
  | .x26 => s.regs.get? .x26

def Gpr.write (s : Machine) : Gpr → Address → Machine
  | .zero, _ => s
  | .x9, val => put s .x9 val
  | .x10, val => put s .x10 val
  | .x11, val => put s .x11 val
  | .x12, val => put s .x12 val
  | .x17, val => put s .x17 val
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
  | x26 =>
    have h : s.regs.get? .x26 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x26 value h]

theorem Gpr.run_write (s : Machine) (g : Gpr) (v : Address) :
    (wX_bits (.Regidx g.number) v).run s = .ok () (g.write s v) := by
  cases g <;> rfl

theorem Frame.writeGpr {p : Placement} {s t : Machine} (frame : Frame p s t)
    (g : Gpr) (v : Address) : Frame p s (g.write t v) := by
  cases g
  · exact frame
  · exact frame.put .x9 v (by decide)
  · exact frame.put .x10 v (by decide)
  · exact frame.put .x11 v (by decide)
  · exact frame.put .x12 v (by decide)
  · exact frame.put .x17 v (by decide)
  · exact frame.put .x18 v (by decide)
  · exact frame.put .x19 v (by decide)
  · exact frame.put .x20 v (by decide)
  · exact frame.put .x26 v (by decide)

def sitePC (base : Address) (i : Fin 50) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def fallPC (base : Address) (i : Fin 50) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def event (base : Address) (i : Fin 50) (address : Address := 0) : Access :=
  observe (sitePC base i) (siteAt i) address

structure Cursor (p : Placement) (initial : Machine) (base : Address) (i : Fin 50) (s : Machine) : Prop where
  frame : Frame p initial s
  pc : s.regs.get? .PC = some (sitePC base i)
  stack : s.regs.get? .x2 = some (stack initial).base
  memory : s.mem = (spillMemory p initial 13).mem

def prepared (base : Address) (i : Fin 50) (s : Machine) : Machine :=
  put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)

def writeAdvance (base : Address) (i : Fin 50) (s : Machine) (g : Gpr) (v next : Address) : Machine :=
  put (g.write (prepared base i s) v) .PC next

theorem write_at {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 50}
    (entry : Entry p actual initial base) (frames : Frame p initial s)
    (pc : s.regs.get? .PC = some (sitePC base i)) (g : Gpr) (v address : Address)
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (g.write (prepared base i s) v))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (obs : observed s (sitePC base i) (siteAt i) = event base i address) :
    let t := writeAdvance base i s g v (sitePC base j)
    BodyReplay base (link initial) s [event base i address] t ∧ Frame p initial t := by
  have following : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]
  have npc : (g.write (prepared base i s) v).regs.get? .nextPC = some (sitePC base j) := by
    cases g <;> simp (config := {decide := true}) only [Gpr.write, prepared, read_put_other, read_put, following]
  have startFrame : Frame p initial (prepared base i s) :=
    frames.put .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) (by decide)
  have frame := (startFrame.writeGpr g v).put .PC (sitePC base j) (by decide)
  have run := step_with_entry entry frames (site_mem i) pc effect npc
  unfold sitePC at obs
  rw [obs] at run
  exact ⟨run, frame⟩

theorem Cursor.writeAt {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 50}
    (entry : Entry p actual initial base) (c : Cursor p initial base i s) (g : Gpr) (v address : Address)
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (g.write (prepared base i s) v))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (obs : observed s (sitePC base i) (siteAt i) = event base i address) :
    let t := writeAdvance base i s g v (sitePC base j)
    BodyReplay base (link initial) s [event base i address] t ∧ Cursor p initial base j t := by
  obtain ⟨run, frame⟩ := write_at entry c.frame c.pc g v address effect next obs
  refine ⟨run, ⟨frame, read_put _ _ _, ?_, ?_⟩⟩
  · cases g <;> simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, c.stack]
  · cases g <;> exact c.memory

theorem Cursor.addAt {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 50}
    (entry : Entry p actual initial base) (c : Cursor p initial base i s) (dst src : Gpr) (val : Address)
    (imm : BitVec 12) (known : src.read (prepared base i s) = some val)
    (opcode : (siteAt i).scalar = .ITYPE (imm, .Regidx src.number, .Regidx dst.number, .ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst (val + imm.signExtend 64) (sitePC base j)
    BodyReplay base (link initial) s [event base i] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ 0 ?_ next ?_
  · rw [opcode]
    exact Discv5.Bucket.RISCV64.add_immediate _ _ _ _ (src.run_read _ _ known) (dst.run_write _ _)
  · have noData : effectiveAddress s (siteAt i) = 0 := by simp [effectiveAddress, opcode]
    simp only [observed, noData, event]

theorem Cursor.sumAt {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 50}
    (entry : Entry p actual initial base) (c : Cursor p initial base i s) (dst lhs rhs : Gpr) (x y : Address)
    (knownX : lhs.read (prepared base i s) = some x) (knownY : rhs.read (prepared base i s) = some y)
    (opcode : (siteAt i).scalar = .RTYPE (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, .ADD))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst (x + y) (sitePC base j)
    BodyReplay base (link initial) s [event base i] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ 0 ?_ next ?_
  · rw [opcode]
    simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar,
      Discv5.LogDistance.RISCV64.executeScalar, execute_RTYPE, run_bind, run_pure,
      lhs.run_read _ _ knownX, rhs.run_read _ _ knownY, dst.run_write _ _]
    rfl
  · have noData : effectiveAddress s (siteAt i) = 0 := by simp [effectiveAddress, opcode]
    simp only [observed, noData, event]

theorem Cursor.upperAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 50}
    {actual : Nat} (entry : Entry p actual initial base) (c : Cursor p initial base i s) (dst : Gpr) (imm : BitVec 20)
    (opcode : (siteAt i).scalar = .UTYPE (imm, .Regidx dst.number, .LUI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst ((imm ++ 0#12).signExtend 64) (sitePC base j)
    BodyReplay base (link initial) s [event base i] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ 0 ?_ next ?_
  · rw [opcode]
    simp only [executeScalar, execute_UTYPE, run_bind, run_pure,
      show sign_extend (m := 64) (imm +++ 0#12) = (imm ++ 0#12).signExtend 64 from rfl,
      dst.run_write _ _]
    rfl
  · have noData : effectiveAddress s (siteAt i) = 0 := by simp [effectiveAddress, opcode]
    simp only [observed, noData, event]

theorem Cursor.maskAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 50}
    {actual : Nat} (entry : Entry p actual initial base) (c : Cursor p initial base i s)
    (dst src : Gpr) (value : Address) (imm : BitVec 12)
    (known : src.read (prepared base i s) = some value)
    (opcode : (siteAt i).scalar = .ITYPE (imm, .Regidx src.number, .Regidx dst.number, .ANDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst (value &&& imm.signExtend 64) (sitePC base j)
    BodyReplay base (link initial) s [event base i] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ 0 ?_ next ?_
  · rw [opcode]
    simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
      execute_ITYPE, run_bind, run_pure, src.run_read _ _ known,
      show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, dst.run_write _ _]
    rfl
  · have noData : effectiveAddress s (siteAt i) = 0 := by simp [effectiveAddress, opcode]
    simp only [observed, noData, event]

end Discv5.SendPacket.RISCV64
