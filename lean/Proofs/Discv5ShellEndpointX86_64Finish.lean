import Proofs.Discv5ShellEndpointX86_64Prepare

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr.X86_64 (memory sitePC putReg putMem setLength)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 7000
set_option maxHeartbeats 7500000

def v6Check (profile : Profile) : Nat := 41 + pad profile
def v6Start (profile : Profile) : Nat := 46 + pad profile
def mappedLoad (profile : Profile) : Nat := 66 + pad profile
def finish4PC (profile : Profile) : Nat := 69 + pad profile
def finish6PC (profile : Profile) : Nat := 86 + pad profile
def rejectPC (profile : Profile) : Nat := 116 + pad profile

def memory4 (s : Cpu) (ip : Address) : Mem :=
  let address := (portMemory s).writeSize .d (output s + BitVec.ofNat 64 16) ip
  address.writeSize .q (output s + BitVec.ofNat 64 8) 4

def memory6 (s : Cpu) : Mem :=
  let first := (portMemory s).writeSize .q (output s + BitVec.ofNat 64 16) (s.mem.readSize .q (input s+8#64))
  let second := first.writeSize .q (output s + BitVec.ofNat 64 24) (s.mem.readSize .q (input s+16#64))
  second.writeSize .q (output s + BitVec.ofNat 64 8) 6

def trace4 (profile : Profile) (s : Cpu) : List Access :=
  let off := finish4PC profile
  [writing s off 3 16 4, writing s (off+3) 8 8 8, plain s (off+11) 5, returning s (off+16)]

def trace6 (profile : Profile) (s : Cpu) : List Access :=
  let off := finish6PC profile
  [reading s off 4 8 8, writing s (off+4) 4 16 8, reading s (off+8) 4 16 8,
   writing s (off+12) 4 24 8, writing s (off+16) 8 8 8, plain s (off+24) 5, returning s (off+29)]

structure Stable (s t : Cpu) : Prop where
  regs : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  effects : Effects s t

theorem Stable.input {s t : Cpu} (same : Stable s t) : t.regs.rdi = input s :=
  same.regs .rdi (by decide) (by decide) (by decide)

theorem Stable.output {s t : Cpu} (same : Stable s t) : t.regs.rsi = output s :=
  same.regs .rsi (by decide) (by decide) (by decide)

theorem Stable.stack {s t : Cpu} (same : Stable s t) : t.regs.rsp = s.regs.rsp :=
  same.regs .rsp (by decide) (by decide) (by decide)

theorem Stable.reg {s t : Cpu} (same : Stable s t) (r : GPR) (ok : r = .rax ∨ r = .rcx ∨ r = .rdx)
    (v pc : Address) : Stable s (putReg t r v pc) := by
  refine ⟨?_, same.effects⟩
  intro i a b c
  have distinct : i ≠ r := by rcases ok with h | h | h <;> subst r <;> assumption
  change (t.regs.set r v).get i = _
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm distinct)]
  exact same.regs i a b c

theorem Stable.mem {s t : Cpu} (same : Stable s t) (m : Mem) (pc : Address) :
    Stable s (putMem t m pc) := ⟨same.regs, same.effects⟩

theorem Stable.rip {s t : Cpu} (same : Stable s t) (pc : Address) : Stable s (t.setRip pc) := ⟨same.regs, same.effects⟩

theorem Stable.flags {s t : Cpu} (same : Stable s t) (f : Flags) (pc : Address) (df : f.df = t.flags.df) :
    Stable s (setFlagsAt t f pc) := by
  exact ⟨same.regs, df.trans same.effects.1, same.effects.2⟩

theorem Stable.returned {s t : Cpu} (same : Stable s t) (live : t.ms = none) :
    let final := {t with regs := t.regs.set .rsp (s.regs.rsp + 8#64), rip := continuation s}
    Preserved s final ∧ Effects s final := by
  dsimp only
  refine ⟨⟨live,rfl,rfl,?_⟩, same.effects⟩
  intro i h
  have h0 : i ≠ .rax := fun x => h (x ▸ by simp)
  have h1 : i ≠ .rcx := fun x => h (x ▸ by simp)
  have h2 : i ≠ .rdx := fun x => h (x ▸ by simp)
  have h3 : i ≠ .rsp := fun x => h (x ▸ by simp)
  change (t.regs.set .rsp (s.regs.rsp+8#64)).get i = _
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm h3)]
  exact same.regs i h0 h1 h2

theorem stable_dispatch (profile : Profile) (s : Cpu) : Stable s (dispatched profile s) := by
  refine ⟨?_, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  intro i h0 h1 _
  simp [dispatched, portStored, swapped, portLoaded, cleared, Discv5.ShellSockaddr.X86_64.clearedRax,
    putReg, putMem, Cpu.undefBit, Oracle.draw, Regs.get_set_ne, Ne.symm h0, Ne.symm h1]

structure Ending (profile : Profile) (s t : Cpu) (trace : List Access) (mem : Mem) (status : Address) : Prop where
  proved : ∃ final, Segment profile s.rip (continuation s) t trace final ∧
    final.mem = mem ∧ final.regs.rax = status ∧ Frame s final.mem ∧ Preserved s final ∧ Effects s final

theorem finish4 {profile : Profile} {g : Grants} {s t : Cpu} (entry : Entry profile g s)
    (cur : Cursor profile s (finish4PC profile) t) (same : Stable s t) (mem : t.mem = portMemory s) :
    Ending profile s t (trace4 profile s) (memory4 s (t.getReg .d .rdx)) 1 := by
  let pc := finish4PC profile
  have st : At profile pc ⟨.mov .d (memory .rsi 16) (.reg .rdx), 3⟩ := by cases profile <;> decide +kernel
  have tag : At profile (pc+3) (storeFamily 4) := by cases profile <;> decide +kernel
  have stat : At profile (pc+3+8) (setLength 1) := by cases profile <;> decide +kernel
  have ret : At profile (pc+3+8+5) ⟨.ret,1⟩ := by cases profile <;> decide +kernel
  obtain ⟨c1, l1⟩ := store entry cur .d (.reg .rdx) (.inl ⟨_,rfl⟩) 16 3 same.output (by decide) st
  obtain ⟨c2, l2⟩ := store entry c1 .q (.imm 4) (.inr ⟨_,rfl⟩) 8 8 same.output (by decide) tag
  obtain ⟨c3, l3⟩ := length_reg entry c2 1 stat
  have step := return_step entry c3 ret same.stack
  have s3 : Stable s c3.state := (same.mem _ _ |>.mem _ _).reg .rax (.inl rfl) _ _
  obtain ⟨abi, effects⟩ := s3.returned cur.live
  refine ⟨⟨_, l1.append (l2.append (l3.append step)), ?_, rfl, c3.frame, abi, effects⟩⟩
  unfold memory4
  change (t.mem.writeSize .d (output s+16#64) (t.getReg .d .rdx)).writeSize .q (output s+8#64) 4 = _
  rw [mem]

theorem finish6 {profile : Profile} {g : Grants} {s t : Cpu} (entry : Entry profile g s)
    (cur : Cursor profile s (finish6PC profile) t) (same : Stable s t) (mem : t.mem = portMemory s) :
    Ending profile s t (trace6 profile s) (memory6 s) 1 := by
  let pc := finish6PC profile
  have ld1 : At profile pc ⟨.mov .q (.reg .rdx) (memory .rdi 8), 4⟩ := by cases profile <;> decide +kernel
  have st1 : At profile (pc+4) ⟨.mov .q (memory .rsi 16) (.reg .rdx), 4⟩ := by cases profile <;> decide +kernel
  have ld2 : At profile (pc+4+4) ⟨.mov .q (.reg .rdx) (memory .rdi 16), 4⟩ := by cases profile <;> decide +kernel
  have st2 : At profile (pc+4+4+4) ⟨.mov .q (memory .rsi 24) (.reg .rdx), 4⟩ := by cases profile <;> decide +kernel
  have tag : At profile (pc+4+4+4+4) (storeFamily 6) := by cases profile <;> decide +kernel
  have stat : At profile (pc+4+4+4+4+8) (setLength 1) := by cases profile <;> decide +kernel
  have ret : At profile (pc+4+4+4+4+8+5) ⟨.ret,1⟩ := by cases profile <;> decide +kernel
  obtain ⟨c1, l1⟩ := load entry cur .rdx .q 8 4 same.input (by decide) ld1
  obtain ⟨c2, l2⟩ := store entry c1 .q (.reg .rdx) (.inl ⟨_,rfl⟩) 16 4 same.output (by decide) st1
  obtain ⟨c3, l3⟩ := load entry c2 .rdx .q 16 4 same.input (by decide) ld2
  obtain ⟨c4, l4⟩ := store entry c3 .q (.reg .rdx) (.inl ⟨_,rfl⟩) 24 4 same.output (by decide) st2
  obtain ⟨c5, l5⟩ := store entry c4 .q (.imm 6) (.inr ⟨_,rfl⟩) 8 8 same.output (by decide) tag
  obtain ⟨c6, l6⟩ := length_reg entry c5 1 stat
  have stop := return_step entry c6 ret same.stack
  have s6 : Stable s c6.state := ((same.reg .rdx (.inr (.inr rfl)) _ _ |>.mem _ _).reg .rdx
    (.inr (.inr rfl)) _ _ |>.mem _ _ |>.mem _ _).reg .rax (.inl rfl) _ _
  obtain ⟨abi, effects⟩ := s6.returned cur.live
  refine ⟨⟨_, l1.append (l2.append (l3.append (l4.append (l5.append (l6.append stop))))),
    ?_, rfl, c6.frame, abi, effects⟩⟩
  unfold memory6
  simp only [putReg, putMem, Value.writeView_q, Cpu.getReg, Value.trunc_q, Cpu.readOperand,
    Regs.get_set_same, mem, Bool.false_eq_true, if_false]

end Discv5.ShellEndpoint.X86_64
