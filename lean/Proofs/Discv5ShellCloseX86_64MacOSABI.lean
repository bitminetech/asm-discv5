import Proofs.Discv5ShellCloseX86_64MacOSResult

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills spill_one_less)
open Discv5.ShellClose.X86_64.Linux (zeroStatus)

set_option maxRecDepth 5500
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000

def Ambient (s t : Cpu) : Prop :=
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.flags.df = s.flags.df ∧
    t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

theorem Ambient.trans {s t u : Cpu} (a : Ambient s t) (b : Ambient t u) : Ambient s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

private theorem completion_ambient (regs : Discv5.ShellNow.X86_64.MacOS.Completion) (s : Cpu) :
    Ambient s (regs.finish s) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change (((s.mxcsr &&& 0xffffffc0#32) ||| (regs.mxcsr &&& 0x3f#32)) &&& 0xffffffc0#32) = _
  simp [BitVec.and_or_distrib_right, BitVec.and_assoc]

private theorem bind_ambient (base : Val) (loader : Loader) (regs : Registers) (s : Cpu) :
    Ambient s (binderReturn base loader regs s) :=
  completion_ambient regs.binder {s with regs := {s.regs with rsp := s.regs.rsp + 8}}

private theorem close_ambient (regs : Registers) (c : Completion) (s : Cpu) :
    Ambient s (closeReturn regs c s) :=
  completion_ambient {regs.close with value := c.result.zeroExtend 64} s

theorem site_ambient (i : Site) (s : Cpu) (live : s.ms = none) : Ambient s (step i.opcode s) := by
  have main (n : Fin 23) :
      n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨
      n.val = 6 ∨ n.val = 7 ∨ n.val = 8 ∨ n.val = 9 ∨ n.val = 10 ∨ n.val = 11 ∨
      n.val = 12 ∨ n.val = 13 ∨ n.val = 14 ∨ n.val = 15 ∨ n.val = 16 ∨ n.val = 17 ∨
      n.val = 18 ∨ n.val = 19 ∨ n.val = 20 ∨ n.val = 21 ∨ n.val = 22 := by omega
  cases i
  case' wrapper n =>
    obtain ⟨n, fit⟩ := n
    have choice := main ⟨n,fit⟩
    dsimp only at choice
    rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case' helper n =>
    obtain ⟨n,fit⟩ := n
    have choice : n = 0 ∨ n = 1 := by omega
    rcases choice with rfl | rfl
  case' common n =>
    obtain ⟨n,fit⟩ := n
    have choice : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases choice with rfl | rfl | rfl
  all_goals
    change Ambient s (step _ s)
    first | rfl |
      simp [Ambient, Site.opcode, Site.bytes, Site.section, Site.offset, Site.width,
        mainImage, mainWidths, mainOffsets, stubImage, helperImage, commonImage, decode,
        Discv5.ShellClock.X86_64.Macos.decode, step, live, Cpu.stopped, wellFormed2, Operand.isMem,
        Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand,
        Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get,
        Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.sub, Flags.add, Flags.logic,
        Flags.fromResult, Cpu.setRipChecked, Cpu.halt] <;>
      (try split) <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult]
  all_goals split <;> simp

theorem Prefix.ambient {base stop : Val} {loader : Loader} {regs : Registers} {c : Completion}
    {s t : Cpu} {events : List Observation} (run : Prefix base stop loader regs c s events t) : Ambient s t := by
  induction run with
  | empty => exact ⟨rfl,rfl,rfl,rfl⟩
  | next step tail ih =>
    cases step with
    | instruction site live => exact (site_ambient site _ live).trans ih
    | bind => exact (bind_ambient base loader regs _).trans ih
    | close => exact (close_ambient regs c _).trans ih

theorem readySaved {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) (c : Completion) {k : Nat} (fit : k < 6) :
    (ready loader regs c s).mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k) := by
  have pos : 0 < k+1 := by omega
  have room : k+1 ≤ 10 := by omega
  have saved := savedSpill entry 6 (by decide) fit
  by_cases h : found s = closed
  · rw [ready, if_pos h, (afterBranchFacts entry).2.1]
    exact saved
  · rw [ready, if_neg h]
    change (atClose loader regs s).mem.readSize .q (spillAddress s (k+1)) = _
    rw [(closeFacts entry regs).2.1]
    have native : (callMemory s).readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k) := by
      unfold callMemory markedMemory
      rw [stack_spill entry _ _ pos (by decide) room (by decide) (by omega),
        markPreservesStack entry _ pos room]
      exact saved
    cases mode : loader.binding with
    | resolved => simpa only [closeMemory, mode] using native
    | unresolved =>
      simp only [closeMemory, mode, lateMemory, helperMemory, indexMemory]
      rw [bindPreservesStack entry _ pos room,
        stack_spill entry _ _ pos (by decide) room (by decide) (by omega),
        stack_spill entry _ _ pos (by decide) room (by decide) (by omega)]
      exact native

theorem restored_register {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) (c : Completion) {k : Nat} (fit : k < 6) :
    (terminal loader regs c s).regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
  let u := ready loader regs c s
  let z := zeroStatus u
  let v := undoAlign z
  have facts := readyFacts entry regs c
  have zf := zeroFacts u
  have site : v.rip = (wrap 16).address s.rip := by
    change z.rip + 4 = s.rip + 46
    rw [zf.2.2.2.1, facts.2.2.1]
    change s.rip + 40 + 2 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  have stack : v.regs.rsp = spillAddress s 6 := by
    change z.regs.rsp + 8#64 = _
    rw [zf.2.2.1, facts.2.2.2, ← show spillAddress s 6 - 8#64 = spillAddress s 7 from spill_one_less _ _,
      BitVec.sub_add_cancel]
  let w := popState v 6
  have p := pops_register s v site stack (zf.1.trans facts.1) 6 k (by decide) fit
  have vm : v.mem = u.mem := zf.2.1
  have restored : w.regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
    rw [p, if_pos (by omega), vm]
    exact readySaved entry regs c fit
  have h : (terminal loader regs c s).regs.get (spillRegister k) = w.regs.get (spillRegister k) := by
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact h.trans restored

end Discv5.ShellClose.X86_64.MacOS
