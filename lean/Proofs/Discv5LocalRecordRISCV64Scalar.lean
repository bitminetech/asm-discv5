import Proofs.Discv5LocalRecordRISCV64Prologue
import Proofs.Discv5ENRTextDecodeRISCV64Scalar
import Proofs.Discv5ChallengeFindRISCV64Loans
import Proofs.Discv5ActionRISCV64Reserve

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement Access view observe executeScalar)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

inductive Gpr where
  | zero | x5 | x6 | x9 | x10 | x11 | x12 | x17 | x18 | x19
  deriving DecidableEq

def Gpr.number : Gpr → BitVec 5
  | .zero => 0
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x9 => 9
  | .x18 => 18
  | .x5 => 5
  | .x6 => 6
  | .x17 => 17
  | .x19 => 19

def Gpr.read (s : Machine) : Gpr → Option Address
  | .zero => some 0
  | .x10 => s.regs.get? .x10
  | .x11 => s.regs.get? .x11
  | .x12 => s.regs.get? .x12
  | .x9 => s.regs.get? .x9
  | .x18 => s.regs.get? .x18
  | .x5 => s.regs.get? .x5
  | .x6 => s.regs.get? .x6
  | .x17 => s.regs.get? .x17
  | .x19 => s.regs.get? .x19

def Gpr.write (s : Machine) : Gpr → Address → Machine
  | .zero, _ => s
  | .x10, val => put s .x10 val
  | .x11, val => put s .x11 val
  | .x12, val => put s .x12 val
  | .x9, val => put s .x9 val
  | .x18, val => put s .x18 val
  | .x5, val => put s .x5 val
  | .x6, val => put s .x6 val
  | .x17, val => put s .x17 val
  | .x19, val => put s .x19 val

theorem Gpr.run_read (s : Machine) (g : Gpr) (value : Address) (known : g.read s = some value) :
    (rX_bits (.Regidx g.number)).run s = .ok value s := by
  cases g with
  | zero =>
    have h : 0#64 = value := Option.some.inj known
    subst value
    rfl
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
  | x9 =>
    have h : s.regs.get? .x9 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x9 value h]
  | x18 =>
    have h : s.regs.get? .x18 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x18 value h]
  | x5 =>
    have h : s.regs.get? .x5 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x5 value h]
  | x6 =>
    have h : s.regs.get? .x6 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x6 value h]
  | x17 =>
    have h : s.regs.get? .x17 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x17 value h]
  | x19 =>
    have h : s.regs.get? .x19 = some value := known
    simp [Gpr.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x19 value h]

theorem Gpr.run_write (s : Machine) (g : Gpr) (v : Address) :
    (wX_bits (.Regidx g.number) v).run s = .ok () (g.write s v) := by
  cases g <;> rfl

theorem Frame.writeGpr {p : Placement} {s t : Machine} (frame : Frame p s t)
    (g : Gpr) (v : Address) : Frame p s (g.write t v) := by
  cases g
  · exact frame
  · exact frame.put .x5 v (by decide)
  · exact frame.put .x6 v (by decide)
  · exact frame.put .x9 v (by decide)
  · exact frame.put .x10 v (by decide)
  · exact frame.put .x11 v (by decide)
  · exact frame.put .x12 v (by decide)
  · exact frame.put .x17 v (by decide)
  · exact frame.put .x18 v (by decide)
  · exact frame.put .x19 v (by decide)

def sitePC (base : Address) (i : Fin 46) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def event (base : Address) (i : Fin 46) (address : Address := 0) : Access :=
  observe (sitePC base i) (siteAt i) address

structure Cursor (p : Placement) (initial : Machine) (base : Address) (i : Fin 46) (s : Machine) : Prop where
  frame : Frame p initial s
  pc : s.regs.get? .PC = some (sitePC base i)
  stack : s.regs.get? .x2 = some (stack initial).base
  memory : s.mem = (spillMemory p initial 13).mem

def prepared (base : Address) (i : Fin 46) (s : Machine) : Machine :=
  put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)

def writeAdvance (base : Address) (i : Fin 46) (s : Machine) (g : Gpr) (v next : Address) : Machine :=
  put (g.write (prepared base i s) v) .PC next

theorem write_at {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 46}
    (entry : Entry p initial base) (frames : Frame p initial s)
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

theorem Cursor.writeAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 46}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (g : Gpr) (v address : Address)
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

theorem Cursor.addAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 46}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst src : Gpr) (val : Address)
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

theorem Cursor.sumAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 46}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst lhs rhs : Gpr) (x y : Address)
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

theorem bounded_span {region : Region} {off n : Nat} (valid : region.Valid)
    (fit : off + n ≤ region.size) : Span region (region.base + BitVec.ofNat 64 off) n :=
  Discv5.Action.RISCV64.region_span valid fit

theorem Cursor.loadAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 46}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst src : Gpr)
    (pointer : Address) (imm : BitVec 12) (address : Address)
    (addr : pointer + imm.signExtend 64 = address)
    (source : src.read (prepared base i s) = some pointer)
    (readonly : ∀ k < 8, ReadOnly p initial (address + BitVec.ofNat 64 k))
    (aligned : address.toNat % 8 = 0)
    (opcode : (siteAt i).scalar = .LOAD (imm, .Regidx src.number, .Regidx dst.number, false, 8))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (obs : observed s (sitePC base i) (siteAt i) = event base i address) :
    let t := writeAdvance base i s dst (mappedBytes (view p initial) address 8) (sitePC base j)
    BodyReplay base (link initial) s [event base i address] t ∧ Cursor p initial base j t := by
  let u := prepared base i s
  have f : Frame p initial u := c.frame.put .nextPC _ (by decide)
  have one : ReadOnly p initial address := by
    have hit := readonly 0 (by decide)
    simpa only [BitVec.add_zero] using hit
  have word := entry.platform.readWord u f.stable address (fun k hk => .inl (readonly k hk)) aligned
  have transform := entry.platform.readAddress u f.stable address (.inl one)
  obtain ⟨status, mode, hstatus, mprv, trans⟩ := entry.platform.dataProfile u f.stable
  have priv : u.regs.get? .cur_privilege = some .User := by
    rw [f.stable.1.registers _ (by decide)]
    exact entry.platform.user
  have exactWord := Discv5.ENRTextDecode.RISCV64.word_read (.Regidx src.number) _ _
    (src.run_read u _ source) addr transform status mode hstatus mprv priv trans aligned word.ordinary
  have same : mappedBytes (view p u) address 8 = mappedBytes (view p initial) address 8 :=
    Discv5.ChallengeFind.RISCV64.mappedBytes_equal _ _ _ _ (fun k hk =>
      read_unchanged entry f (.inr (readonly k hk)))
  rw [same] at exactWord
  refine c.writeAt entry dst _ address ?_ next obs
  rw [opcode]
  exact Discv5.ENRTextDecode.RISCV64.execute_word_load _ _ _ _ exactWord (dst.run_write _ _)

end Discv5.LocalRecord.RISCV64
