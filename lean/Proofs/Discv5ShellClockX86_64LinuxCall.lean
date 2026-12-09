import Proofs.Discv5ShellClockX86_64LinuxStack

namespace Discv5.ShellClock.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
open Discv5.Bucket.X86_64 (spillAddress spills immediate_sub call_effect)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def allocated (s : Cpu) : Cpu :=
  let t := afterPush s 6
  (((t.setFlags (Flags.sub .q t.regs.rsp 8 t.flags)).setReg .q .rsp (t.regs.rsp - 8)).setRip (s.rip + 14#64))

def savedOutput (s : Cpu) : Cpu :=
  step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (allocated s)

def initialized (s : Cpu) : Cpu :=
  step ⟨.mov .d (.reg .rbp) (.imm 8), 5⟩ (savedOutput s)

def childEntry (s : Cpu) : Cpu :=
  ((initialized s).push .q (s.rip + 27#64)).setRip (childBase s.rip)

theorem prepared_facts {g : Grants} {s : Cpu} (entry : Entry g s) :
    (allocated s).ms = none ∧ (savedOutput s).ms = none ∧ (initialized s).ms = none ∧
    (allocated s).rip = pcAt s.rip 7 ∧ (savedOutput s).rip = pcAt s.rip 8 ∧
    (initialized s).rip = pcAt s.rip 9 ∧
    (allocated s).mem = spills s 6 ∧ (savedOutput s).mem = spills s 6 ∧ (initialized s).mem = spills s 6 ∧
    (initialized s).regs.rbx = output s ∧ (initialized s).regs.rbp = 8#64 ∧
    (initialized s).regs.rsp = spillAddress s 7 := by
  simp [allocated, savedOutput, initialized, afterPush, output, step, wellFormed2, Operand.isMem,
    Cpu.stopped, entry.live, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask,
    pcAt, offset, offsets, spillAddress, BitVec.sub_sub, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, BitVec.and_allOnes⟩

theorem call_target (base : Val) : base + 22#64 + 5#64 + (-91) = childBase base := by
  unfold childBase
  rw [BitVec.sub_eq_add_neg]
  bv_decide

theorem child_pc (s : Cpu) : (childEntry s).rip = childBase s.rip := by rfl

theorem child_stack {g : Grants} {s : Cpu} (entry : Entry g s) :
    (childEntry s).regs.rsp = spillAddress s 8 := by
  change (initialized s).regs.rsp - 8#64 = _
  rw [(prepared_facts entry).2.2.2.2.2.2.2.2.2.2.2, Discv5.Bucket.X86_64.spill_one_less]

theorem targetCanonical {g : Grants} {s : Cpu} (entry : Entry g s) : canonical (childBase s.rip) = true := by
  have inside : (childText s.rip).Contains (childBase s.rip) := by
    have h := region_offset _ entry.childCodeValid 0 (by change 0 < 61; decide)
    simpa [childText] using h
  exact (entry.codeGrant _ (Or.inr inside)).2

theorem call_step {g : Grants} {s : Cpu} (entry : Entry g s) (r : RandomCompletion) :
    Replay r s.rip (continuation s) (output s) (initialized s)
      [⟨s.rip + 22#64, 5, none, some (spillAddress s 8, 8), none⟩] (childEntry s) := by
  have facts := prepared_facts entry
  have mem : CodeStable s (initialized s) := by
    intro a code
    rw [facts.2.2.2.2.2.2.2.2.1]
    exact spills_outside entry 6 (by decide) (fun stack => (entry.codeApart _ (by simp)).1 a code stack)
  have canon : canonical ((initialized s).rip + 5#64 + (-91)) = true := by
    rw [facts.2.2.2.2.2.1]
    change canonical (s.rip + 22#64 + 5#64 + (-91)) = true
    rw [call_target]
    exact targetCanonical entry
  have stepEq : step ⟨.call (.rel (-91)), 5⟩ (initialized s) = childEntry s := by
    rw [call_effect _ _ facts.2.2.1 canon, facts.2.2.2.2.2.1]
    change ((initialized s).push .q (s.rip + 22#64 + 5#64)).setRip (s.rip + 22#64 + 5#64 + (-91)) = _
    rw [call_target]
    simp [childEntry, BitVec.add_assoc]
  have run := userStep entry r 9 _ rfl facts.2.2.1 mem facts.2.2.2.2.2.1 stepEq
  change Replay r s.rip (continuation s) (output s) (initialized s)
    [⟨(initialized s).rip, 5, none, some ((initialized s).regs.rsp - 8#64, 8), none⟩] (childEntry s) at run
  rw [facts.2.2.2.2.2.1, facts.2.2.2.2.2.2.2.2.2.2.2, Discv5.Bucket.X86_64.spill_one_less] at run
  exact run

theorem prepare {g : Grants} {s : Cpu} (entry : Entry g s) (r : RandomCompletion) :
    Replay r s.rip (continuation s) (output s) s
      (prologueTrace s 6 ++ [observe (afterPush s 6) 6, observe (allocated s) 7,
        observe (savedOutput s) 8, ⟨s.rip + 22#64, 5, none, some (spillAddress s 8, 8), none⟩]) (childEntry s) := by
  have facts := prepared_facts entry
  have stable (m : Cpu) (same : m.mem = spills s 6) : CodeStable s m := by
    intro a code
    rw [same]
    exact spills_outside entry 6 (by decide) (fun stack => (entry.codeApart _ (by simp)).1 a code stack)
  have pushLive : (afterPush s 6).ms = none := entry.live
  have alloc : step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ (afterPush s 6) = allocated s := by
    rw [immediate_sub _ _ _ _ pushLive]
    simp [allocated, afterPush, Regs.get, offsets, BitVec.add_assoc]
  have x6 := userStep entry r 6 _ rfl pushLive (afterPush_stable entry 6 (by decide)) rfl alloc
  have x7 := userStep entry r 7 _ rfl facts.1 (stable _ facts.2.2.2.2.2.2.1) facts.2.2.2.1 rfl
  have x8 := userStep entry r 8 _ rfl facts.2.1 (stable _ facts.2.2.2.2.2.2.2.1) facts.2.2.2.2.1 rfl
  have x9 := call_step entry r
  simpa [List.append_assoc] using (pushes entry r 6 (by decide)).append (x6.append (x7.append (x8.append x9)))

end Discv5.ShellClock.X86_64.Linux
