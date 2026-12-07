import Proofs.Discv5ReqidOutX86_64Stack
import Proofs.Discv5IPLANX86_64Steps
import Proofs.Discv5ENREndpointX86_64Control

namespace Discv5.ReqidOut.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (immediate_add immediate_sub)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def ambient (s : Cpu) : Cpu :=
  {s with
    regs := default
    rip := 0
    mem := default
    flags := {df := s.flags.df}
    oracle := .zero}

structure Cursor (initial : Cpu) (i : Site) (s : Cpu) : Prop where
  pc : s.rip = sitePC initial.rip i
  live : s.ms = none
  frame : StackFrame initial s.mem
  stable : ambient s = ambient initial

def event (base : Address) (i : Site) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, none⟩

theorem site_add (base : Address) (i j : Site) (n : Address)
    (next : BitVec.ofNat 64 offsets[i.val]! + n = BitVec.ofNat 64 offsets[j.val]!) :
    sitePC base i + n = sitePC base j := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) next

theorem site_canonical {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site) :
    canonical (sitePC s.rip i) = true :=
  entry.callerCanonical offsets[i.val]! ((by decide +kernel : ∀ j : Site, offsets[j.val]! < 52) i)

theorem Cursor.instruction {a : Authority} {initial s t : Cpu} {i : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (effect : step (instructionAt i) s = t)
    (observation : observe s (instructionAt i) = e) :
    Replay initial.rip (continuation initial) s [e] t := by
  have replay := retireAt entry i (start.frame.outside.caller entry) start.live start.pc effect
  rwa [observation] at replay

theorem Cursor.scalar {a : Authority} {initial s t : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (effect : step (instructionAt i) s = t)
    (here : t.rip = sitePC initial.rip j) (memory : t.mem = s.mem) (stays : ambient t = ambient s)
    (observation : observe s (instructionAt i) = e) :
    Replay initial.rip (continuation initial) s [e] t ∧ Cursor initial j t :=
  ⟨start.instruction entry effect observation, here, (congrArg Cpu.ms stays).trans start.live,
    memory.symm ▸ start.frame, stays.trans start.stable⟩

def movePC (s : Cpu) (dst : GPR) (value pc : Address) : Cpu :=
  {s with regs := s.regs.set dst value, rip := pc}

theorem Cursor.moveAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine start.scalar (j := j) (t := movePC s dst (s.regs.get src) (sitePC initial.rip j)) entry ?_ rfl rfl rfl ?_
  · rw [op, step_mov_reg_reg .q dst src start.live, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q, Cpu.getReg]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

def arithmetic (s : Cpu) (kind : BinKind) (r : GPR) (n pc : Address) : Cpu :=
  let x := s.regs.get r
  if kind = .add then
    {s with regs := s.regs.set r (x + n), flags := Flags.add .q x n s.flags, rip := pc}
  else
    {s with regs := s.regs.set r (x - n), flags := Flags.sub .q x n s.flags, rip := pc}

theorem Cursor.arithmeticAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (kind : BinKind) (allowed : kind = .add ∨ kind = .sub)
    (dst : GPR) (value : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin kind .q (.reg dst) (.imm value), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := arithmetic s kind dst value (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  rcases allowed with rfl | rfl
  all_goals
    refine start.scalar (j := j) entry ?_ ?_ ?_ ?_ ?_
    · first
      | rw [op, immediate_add _ _ _ _ start.live, start.pc, site_add _ i j _ next]
      | rw [op, immediate_sub _ _ _ _ start.live, start.pc, site_add _ i j _ next]
      simp [arithmetic, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView_q]
    · rfl
    · rfl
    · rfl
    · unfold event
      rw [op]
      exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

private theorem relative_offset (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).offset s pc = s.regs.get r + delta := by
  simp [Ea.offset, relative]

private theorem relative_addr (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).addr s pc = s.regs.get r + delta :=
  relative_offset s r delta pc

def readEvent (base : Address) (i : Site) (addr : Address) (width : Nat) : Access :=
  ⟨sitePC base i, (instructionAt i).len, some (addr, width), none⟩

theorem Cursor.loadAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem (relative src delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let t := movePC s dst (s.mem.readSize .q addr) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧ Cursor initial j t := by
  dsimp only
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_mov_reg_mem .q dst _ start.live rfl, relative_addr,
        start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  · unfold readEvent
    rw [op]
    simp only [observe, relative_addr, start.pc]

theorem Cursor.leaAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.lea .q dst (relative src delta), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src + delta) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  dsimp only
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_lea .q dst _ start.live rfl, relative_offset,
        start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

end Discv5.ReqidOut.X86_64
