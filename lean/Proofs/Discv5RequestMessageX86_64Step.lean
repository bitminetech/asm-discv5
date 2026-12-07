import Proofs.Discv5RequestMessageX86_64Stack
import Proofs.Discv5IPLANX86_64Steps
import Proofs.Discv5ENREndpointX86_64Control

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (immediate_add immediate_sub)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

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
  entry.codeCanonical (callerCode s) (by simp [code]) _ (site_inside entry i)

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
  simp [Ea.offset, relative, MsgFinish.X86_64.relative]

private theorem relative_addr (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).addr s pc = s.regs.get r + delta :=
  relative_offset s r delta pc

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
    simp only [observe, MsgFinish.X86_64.observe, relative_addr, start.pc, Size.bytes]

def writeEvent (base : Address) (i : Site) (addr : Address) (width : Nat) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, some (addr, width)⟩

theorem Cursor.moveImmAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst : GPR) (value : Address)
    (op : instructionAt i = ⟨.mov .d (.reg dst) (.imm value), 5⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 5#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (Value.trunc .d value) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  dsimp only
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_mov_reg_imm .d dst value start.live, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView, Value.trunc, BitVec.and_assoc]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 5, none, none⟩ : Access)) start.pc

theorem Cursor.branchAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (cc : Cc) (disp : Address) (taken : Bool)
    (op : instructionAt i = ⟨.jcc cc disp, 2⟩) (test : cc.eval s.flags = taken)
    (next : BitVec.ofNat 64 offsets[i.val]! + 2#64 + (if taken then disp else 0#64) =
      BitVec.ofNat 64 offsets[j.val]!) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine start.scalar (j := j) (t := s.setRip (sitePC initial.rip j)) entry ?_ rfl rfl rfl ?_
  · have allowed (h : cc.eval s.flags = true) :
        canonical (s.rip + BitVec.ofNat 64 2 + disp) = true := by
      have yes := test.symm.trans h
      have edge := site_add initial.rip i j (2#64 + disp) (by simpa [yes, BitVec.add_assoc] using next)
      rw [start.pc, BitVec.add_assoc, edge]
      exact site_canonical entry j
    rw [op, step_jcc cc disp start.live allowed, test]
    cases taken
    · change s.setRip (s.rip + 2#64) = _
      rw [start.pc, site_add _ i j 2#64 (by simpa using next)]
    · change s.setRip (s.rip + 2#64 + disp) = _
      rw [start.pc, BitVec.add_assoc, site_add _ i j (2#64 + disp) (by simpa [BitVec.add_assoc] using next)]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 2, none, none⟩ : Access)) start.pc

theorem Cursor.jumpAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (disp : Address) (op : instructionAt i = ⟨.jmp (.rel disp), 2⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + (2#64 + disp) = BitVec.ofNat 64 offsets[j.val]!) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine start.scalar (j := j) (t := s.setRip (sitePC initial.rip j)) entry ?_ rfl rfl rfl ?_
  · have eq : s.rip + BitVec.ofNat 64 2 + disp = sitePC initial.rip j := by
      rw [start.pc, BitVec.add_assoc, site_add _ i j _ next]
    rw [op, step_jmp_rel disp start.live (by rw [eq]; exact site_canonical entry j), eq]
    rfl
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 2, none, none⟩ : Access)) start.pc

end Discv5.RequestMessage.X86_64
