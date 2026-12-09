import Proofs.Discv5EmitFoundRISCV64Prologue
import Proofs.Discv5MsgFinishRISCV64Scalar

namespace Discv5.EmitFound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement Access observe)
open Discv5.MsgFinish.RISCV64 (Gpr)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem Frame.writeGpr {p : Placement} {s t : Machine} (frame : Frame p s t)
    (g : Gpr) (v : Address) : Frame p s (g.write t v) := by
  cases g
  · exact frame
  · exact frame.put .x5 v (by decide)
  · exact frame.put .x9 v (by decide)
  · exact frame.put .x10 v (by decide)
  · exact frame.put .x11 v (by decide)
  · exact frame.put .x12 v (by decide)
  · exact frame.put .x17 v (by decide)
  · exact frame.put .x18 v (by decide)
  · exact frame.put .x19 v (by decide)
  · exact frame.put .x26 v (by decide)

def sitePC (base : Address) (i : Fin 52) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def fallPC (base : Address) (i : Fin 52) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def event (base : Address) (i : Fin 52) (address : Address := 0) : Access :=
  observe (sitePC base i) (siteAt i) address

structure Cursor (p : Placement) (initial : Machine) (base : Address) (i : Fin 52) (s : Machine) : Prop where
  frame : Frame p initial s
  pc : s.regs.get? .PC = some (sitePC base i)
  stack : s.regs.get? .x2 = some (stack initial).base
  memory : s.mem = (spillMemory p initial 13).mem

def prepared (base : Address) (i : Fin 52) (s : Machine) : Machine :=
  put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)

def writeAdvance (base : Address) (i : Fin 52) (s : Machine) (g : Gpr) (v next : Address) : Machine :=
  put (g.write (prepared base i s) v) .PC next

theorem write_at {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 52}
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

theorem Cursor.writeAt {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 52}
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

theorem Cursor.addAt {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 52}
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

theorem Cursor.sumAt {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 52}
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

theorem Cursor.upperAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 52}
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

theorem Cursor.maskAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 52}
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

end Discv5.EmitFound.RISCV64
