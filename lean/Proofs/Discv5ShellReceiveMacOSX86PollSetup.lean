import Proofs.Discv5ShellReceiveMacOSX86WaitChoice

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.Bucket.X86_64 (writeN_outside readN_bit)

def pollLoaded (u : Cpu) : Cpu :=
  {u with regs := u.regs.set .rax (Value.trunc .d (u.mem.readSize .d u.regs.rbx)), rip := u.rip + 2}
def pollFD (u : Cpu) : Cpu :=
  {u with mem := u.mem.writeSize .d (u.regs.rsp + 152) (Value.trunc .d u.regs.rax), rip := u.rip + 7}
def pollFlags (u : Cpu) : Cpu :=
  {u with mem := u.mem.writeSize .d (u.regs.rsp + 156) 1, rip := u.rip + 11}
def pollPointer (u : Cpu) : Cpu :=
  {u with regs := u.regs.set .rdi (u.regs.rsp + 152), rip := u.rip + 8}
def pollCount (u : Cpu) : Cpu :=
  {u with regs := u.regs.set .rsi 1, rip := u.rip + 5}

def singlePollCall (u : Cpu) : Cpu := pollCount (pollPointer (pollFlags (pollFD (pollLoaded u))))

theorem poll_setup_execution (u : Cpu) (live : u.ms = none) :
    step (instruction 136) u = pollLoaded u ∧ step (instruction 137) u = pollFD u ∧
    step (instruction 138) u = pollFlags u ∧ step (instruction 139) u = pollPointer u ∧
    step (instruction 140) u = pollCount u := by
  have decode : instruction 136 = ⟨.mov .d (.reg .rax) (.mem {base := some .rbx}), 2⟩ ∧
      instruction 137 = ⟨.mov .d (.mem (atStack 152)) (.reg .rax), 7⟩ ∧
      instruction 138 = ⟨.mov .d (.mem (atStack 156)) (.imm 1), 11⟩ ∧
      instruction 139 = ⟨.lea .q .rdi (atStack 152), 8⟩ ∧
      instruction 140 = ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ := by decide +kernel
  obtain ⟨a,b,c,d,e⟩ := decode
  rw [a,b,c,d,e]
  refine ⟨?_, stack_register _ _ _ _ _ live, stack_immediate _ _ _ _ _ live,
    stack_address _ _ _ _ live, argument_immediate32 _ _ _ _ live⟩
  simp [pollLoaded, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Regs.get, Value.writeView]

structure PollApart (sp a : Val) : Prop where
  descriptor : ApartBytes (sp + 152) a 4
  flags : ApartBytes (sp + 156) a 4

theorem poll_setup_segment {s u : Cpu} {exports : String → Val}
    (initial : Context s exports u) (outside : ReturnOutside s)
    (pc : u.rip = s.rip + 686) (grant : Excludes s (PollApart u.regs.rsp)) :
    let out := singlePollCall u
    ∃ trace, trace.length = 5 ∧ Segment s.rip (continuation s) u trace out ∧
      Stable s exports out.mem ∧ out.rip = s.rip + 719 ∧ out.ms = none ∧
      out.regs.rsp = u.regs.rsp ∧ out.regs.r12 = u.regs.r12 ∧
      out.regs.rdi = u.regs.rsp + 152 ∧ out.regs.rsi = 1 ∧ out.regs.rdx = u.regs.rdx := by
  let v := pollLoaded u
  let w := pollFD v
  let x := pollFlags w
  let y := pollPointer x
  have vpc : v.rip = pcAt s.rip 137 := by
    change u.rip + 2 = s.rip + 688#64
    rw [pc, BitVec.add_assoc]; rfl
  have wpc : w.rip = pcAt s.rip 138 := by
    change u.rip + 2 + 7 = s.rip + 695#64
    simp [pc, BitVec.add_assoc]
  have xpc : x.rip = pcAt s.rip 139 := by
    change u.rip + 2 + 7 + 11 = s.rip + 706#64
    simp [pc, BitVec.add_assoc]
  have ypc : y.rip = pcAt s.rip 140 := by
    change u.rip + 2 + 7 + 11 + 8 = s.rip + 714#64
    simp [pc, BitVec.add_assoc]
  have stored : Stable s exports w.mem :=
    initial.stable.preserved grant fun _ h =>
      writeN_outside _ _ _ (Value.trunc .d v.regs.rax) 4 h.descriptor
  have saved : Stable s exports x.mem :=
    stored.preserved grant fun _ h => writeN_outside _ _ _ 1 4 h.flags
  have upc : u.rip = pcAt s.rip 136 := pc
  have a := actual_step initial.live (upc ▸ outside 136) initial.stable.image 136 pc
  have b := actual_step (s := v) initial.live (vpc ▸ outside _) initial.stable.image _ vpc
  have c := actual_step (s := w) initial.live (wpc ▸ outside _) stored.image _ wpc
  have d := actual_step (s := x) initial.live (xpc ▸ outside _) saved.image _ xpc
  have e := actual_step (s := y) initial.live (ypc ▸ outside _) saved.image _ ypc
  rw [(poll_setup_execution _ initial.live).1] at a
  rw [(poll_setup_execution v initial.live).2.1] at b
  rw [(poll_setup_execution w initial.live).2.2.1] at c
  rw [(poll_setup_execution x initial.live).2.2.2.1] at d
  rw [(poll_setup_execution y initial.live).2.2.2.2] at e
  refine ⟨_, rfl, a.append (b.append (c.append (d.append e))), saved, ?_,
    initial.live, rfl, rfl, rfl, rfl, rfl⟩
  change u.rip + 2 + 7 + 11 + 8 + 5 = _
  simp [pc, BitVec.add_assoc]

end Discv5.ShellReceive.MacOS.X86_64
