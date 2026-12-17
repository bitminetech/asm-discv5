import Proofs.Discv5LookupAdvanceX86_64Index

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def countNext (pos bound : Address) : Site :=
  if decide (bound.toNat ≤ pos.toNat) then 30 else 23

def countTrace (base q : Address) := [readEvent base 21 (q+48) 8,event base 22]

def countState (base pos bound : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos bound s.flags, rip := sitePC base (countNext pos bound)}

theorem count_run {initial s : Cpu} {q pos bound : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s) (arg : s.regs.rbx = q) (idx : s.regs.r12 = pos)
    (word : s.mem.readSize .q (q+48#64) = bound) (valid : canonical (sitePC initial.rip 30) = true) :
    Replay initial.rip (continuation initial) s (countTrace initial.rip q) (countState initial.rip pos bound s) ∧
      Cursor initial (countNext pos bound) (countState initial.rip pos bound s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos bound s.flags, rip := sitePC initial.rip 22}
  have op : instructionAt 21 = ⟨.bin .cmp .q (.reg .r12) (.mem (relative .rbx 48)),4⟩ := rfl
  have effect : step (instructionAt 21) s = t := by
    rw [op]
    simp [step,Cpu.stopped,cur.live,Cpu.readOperand,Cpu.getReg,Regs.get,Cpu.setFlags,Cpu.setRip,
      wellFormed2,Operand.isMem,Cpu.readMem,
      relative_addr,arg,idx,word,cur.pc,site_add initial.rip 21 22 4#64 (by decide),t]
    intro bad
    contradiction
  have obs : observe s (instructionAt 21) = readEvent initial.rip 21 (q+48) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,Regs.get,arg,cur.pc,Size.bytes]
  have ct : Cursor initial 22 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (bound.toNat ≤ pos.toNat) := by
    change (!(Flags.sub .q pos bound s.flags).cf) = _
    have mask (z : Address) : z &&& 0xffffffffffffffff#64 = z := BitVec.and_allOnes
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, mask]
    by_cases h : pos.toNat < bound.toNat
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 30) (no := 23) entry 2 .ae 24 _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def askNext (pos bound : Address) : Site :=
  if decide (bound.toNat ≤ pos.toNat) then 59 else 34

def askTrace (base q : Address) := [readEvent base 32 (q+48) 8,event base 33]

def askState (base pos bound : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos bound s.flags, rip := sitePC base (askNext pos bound)}

theorem ask_run {initial s : Cpu} {q pos bound : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 32 s) (arg : s.regs.rbx = q) (idx : s.regs.r12 = pos)
    (word : s.mem.readSize .q (q+48#64) = bound) (valid : canonical (sitePC initial.rip 59) = true) :
    Replay initial.rip (continuation initial) s (askTrace initial.rip q) (askState initial.rip pos bound s) ∧
      Cursor initial (askNext pos bound) (askState initial.rip pos bound s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos bound s.flags, rip := sitePC initial.rip 33}
  have op : instructionAt 32 = ⟨.bin .cmp .q (.reg .r12) (.mem (relative .rbx 48)),4⟩ := rfl
  have effect : step (instructionAt 32) s = t := by
    rw [op]
    simp [step,Cpu.stopped,cur.live,Cpu.readOperand,Cpu.getReg,Regs.get,Cpu.setFlags,Cpu.setRip,
      wellFormed2,Operand.isMem,Cpu.readMem,
      relative_addr,arg,idx,word,cur.pc,site_add initial.rip 32 33 4#64 (by decide),t]
    intro bad
    contradiction
  have obs : observe s (instructionAt 32) = readEvent initial.rip 32 (q+48) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,Regs.get,arg,cur.pc,Size.bytes]
  have ct : Cursor initial 33 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (bound.toNat ≤ pos.toNat) := by
    change (!(Flags.sub .q pos bound s.flags).cf) = _
    have mask (z : Address) : z &&& 0xffffffffffffffff#64 = z := BitVec.and_allOnes
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, mask]
    by_cases h : pos.toNat < bound.toNat
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 59) (no := 34) entry 2 .ae 91 _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

end Discv5.LookupAdvance.X86_64
