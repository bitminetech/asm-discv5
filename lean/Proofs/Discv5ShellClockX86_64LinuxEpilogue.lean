import Models.Discv5ShellClockX86_64LinuxSpec
import Proofs.Discv5ShellClockX86_64LinuxPops

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
open Discv5.Bucket.X86_64 (spillAddress spill_one_less immediate_add)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def statusMoved (s u : Cpu) : Cpu :=
  ((u.setReg .q .rax u.regs.rbp).setRip (pcAt s.rip 22))
def stackAdjusted (s u : Cpu) : Cpu :=
  let v := statusMoved s u
  (((v.setFlags (Flags.add .q v.regs.rsp 8 v.flags)).setReg .q .rsp (spillAddress s 6)).setRip (pcAt s.rip 23))

theorem epilogue_setup {g : Grants} {s u : Cpu} (entry : Entry g s) (r : RandomCompletion)
    (pc : u.rip = pcAt s.rip 21) (stack : u.regs.rsp = spillAddress s 7)
    (live : u.ms = none) (stable : CodeStable s u) :
    Replay r s.rip (continuation s) (output s) u
      [observe u 21, observe (statusMoved s u) 22] (stackAdjusted s u) := by
  have mov : step ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ u = statusMoved s u := by
    simp [statusMoved, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.setRip, Cpu.setReg,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, pc, pcAt, offset, offsets, BitVec.add_assoc]
    constructor
    · bv_decide
    · decide +kernel
  have first := userStep entry r 21 _ rfl live stable pc mov
  have adjust : step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ (statusMoved s u) = stackAdjusted s u := by
    rw [immediate_add (statusMoved s u) .rsp 8 4 live]
    have sp : (statusMoved s u).regs.rsp + 8#64 = spillAddress s 6 := by
      change u.regs.rsp + 8#64 = _
      rw [stack, ← spill_one_less, BitVec.sub_add_cancel]
    change (((statusMoved s u).setFlags (Flags.add .q (statusMoved s u).regs.rsp 8 (statusMoved s u).flags)).setReg .q .rsp ((statusMoved s u).regs.rsp + 8#64)).setRip ((statusMoved s u).rip + 4#64) = _
    rw [sp]
    congr 1
    change pcAt s.rip 22 + 4#64 = pcAt s.rip 23
    simp [pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have movedLive : (statusMoved s u).ms = none := live
  have movedStable : CodeStable s (statusMoved s u) := stable
  have second := userStep entry r 22 _ rfl movedLive movedStable rfl adjust
  exact first.append second

theorem epilogue {g : Grants} {s u : Cpu} (entry : Entry g s) (r : RandomCompletion)
    (pc : u.rip = pcAt s.rip 21) (stack : u.regs.rsp = spillAddress s 7)
    (live : u.ms = none) (stable : CodeStable s u)
    (returnMemory : u.mem.readSize .q s.regs.rsp = continuation s)
    (saved : ∀ k < 6, u.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k)) :
    ∃ trace t, Replay r s.rip (continuation s) (output s) u trace t ∧
      trace.length = 9 ∧ trace.filterMap Observation.random = [] ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = u.regs.rbp ∧ t.mem = u.mem ∧
      ∀ k < 6, t.regs.get (Discv5.Bucket.X86_64.spillRegister k) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := by
  let v := stackAdjusted s u
  have pcV : v.rip = pcAt s.rip 23 := rfl
  have spV : v.regs.rsp = spillAddress s 6 := by simp [v, stackAdjusted, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView]
  have liveV : v.ms = none := live
  have stableV : CodeStable s v := stable
  have memV : v.mem.readSize .q s.regs.rsp = continuation s := returnMemory
  have prep := epilogue_setup entry r pc stack live stable
  have pop := pop_replay entry r pcV spV liveV stableV 6 (by decide)
  have ret := return_replay entry r pcV spV liveV stableV memV
  refine ⟨_, returned s v, prep.append (pop.append ret), ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [popTrace]
  · simp [popTrace, observe]
  · simp [returned, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
  · change (popState v 6).regs.rax = u.regs.rbp
    rw [pops_rax s v pcV spV liveV 6 (by decide)]
    simp [v, stackAdjusted, statusMoved, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
  · change (popState v 6).mem = u.mem
    exact (pop_properties s v pcV spV liveV 6 (by decide)).2.1
  · intro k fit
    exact returned_saved s v pcV spV liveV saved k fit

end Discv5.ShellClock.X86_64.Linux
