import Proofs.Discv5ShellReceiveMacOSX86PacketExit

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def senderOutput (s u : Cpu) : Cpu :=
  (testRet (setUnsupported u) .q .rax 3).setRip
    (if u.regs.rax = 0 then pcAt s.rip 176 else pcAt s.rip 163)

theorem sender_transition {s u : Cpu}
    (pc : u.rip = LocalCall.link s.rip .endpoint) (live : u.ms = none)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (landing : canonical (s.rip + 874) = true) :
    ∃ trace, trace.length = 3 ∧ (∀ o ∈ trace, o.read = none ∧ o.write = none) ∧
      Segment s.rip (continuation s) u trace (senderOutput s u) := by
  have start : u.rip = pcAt s.rip 160 := by rw [pc]; rfl
  have pos : u.rip = s.rip + 811 := start
  let v := setUnsupported u
  let w := testRet v .q .rax 3
  have vpc : v.rip = pcAt s.rip 161 := by
    change u.rip + 6 = s.rip + 817#64
    rw [pos, BitVec.add_assoc]; rfl
  have wpc : w.rip = pcAt s.rip 162 := by
    change u.rip + 6 + 3#64 = s.rip + 820#64
    simp [pos, BitVec.add_assoc]
  have first := actual_step live (start ▸ outside _) image _ start
  have second := actual_step (s := v) live (vpc ▸ outside _) image _ vpc
  have third := actual_step (s := w) live (wpc ▸ outside _) image _ wpc
  have enc (i : Fin 3) : instruction ⟨160 + i.val, by have := i.isLt; omega⟩ = senderStatus[i.val]'i.isLt := by
    revert i; decide +kernel
  have assigned : step senderStatus[0] u = v := by
    simp [senderStatus, v, setUnsupported, step, Cpu.stopped, live, Cpu.writeOperand, Cpu.readOperand,
      wellFormed2, Operand.isMem]
    rfl
  rw [show instruction 160 = senderStatus[0] from enc 0, assigned] at first
  rw [show instruction 161 = senderStatus[1] from enc 1,
      show step senderStatus[1] v = w from test_retired v .q .rax 3 live] at second
  have final : step senderStatus[2] w = senderOutput s u := by
    have target : canonical (u.rip + 6 + 3 + 2 + 52) = true := by
      simpa only [pos, BitVec.add_assoc, BitVec.reduceAdd] using landing
    have run := sender_status_execution u live target
    change step senderStatus[2] (step senderStatus[1] (step senderStatus[0] u)) = _ at run
    rw [assigned, show step senderStatus[1] v = w from test_retired v .q .rax 3 live] at run
    rw [run, senderOutput, pos]
    have idle : pcAt s.rip 176 = s.rip + 874 := by rfl
    have packet : pcAt s.rip 163 = s.rip + 822 := by rfl
    simp only [BitVec.add_assoc, BitVec.reduceAdd, idle, packet]
    rfl
  rw [show instruction 162 = senderStatus[2] from enc 2, final] at third
  refine ⟨_, rfl, ?_, first.append (second.append third)⟩
  intro o ho
  simp only [List.mem_append,List.mem_singleton] at ho
  rcases ho with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

structure OutputLoans (s u : Cpu) : Prop where
  stable : ExitImage s u.mem
  sp : u.regs.rsp = s.regs.rsp - 264
  forward : u.flags.df = false
  outside : ReturnOutside s
  landing : canonical (s.rip + 874) = true
  target : canonical (s.rip + 896) = true
  valid : canonical (continuation s) = true
  header : Excludes s (HeaderApart u.regs.r12)
  packet : Excludes s (PacketApart u.regs.r12)
  padding : Excludes s (fun a =>
    ApartBytes (u.regs.r12 + (u.regs.r14 + 56)) a (padCount u.regs.r14))

def senderMemory (u : Cpu) : Mem :=
  if u.regs.rax = 0 then idleMemory u.mem u.regs.r12 47
  else deliveredMemory u.mem u.regs.r12 u.regs.r14

def SenderAccess (s u : Cpu) (o : Access) :=
  PacketAccess s u.regs.r12 u.regs.r14.toNat o ∨ o ∈ idleAccess (senderOutput s u)

theorem sender_finished {s u : Cpu}
    (loans : OutputLoans s u) (pc : u.rip = LocalCall.link s.rip .endpoint)
    (live : u.ms = none) (fit : u.regs.r14 ≤ 1280) :
    ∃ trace t, Segment s.rip (continuation s) u trace t ∧ trace.length ≤ 30 ∧
      (∀ o ∈ trace, SenderAccess s u o) ∧ Restored s t ∧ t.mem = senderMemory u := by
  obtain ⟨front, n, quiet, run⟩ :=
    sender_transition pc live loans.stable.image loans.outside loans.landing
  let v := senderOutput s u
  have start : v.rip = if u.regs.rax = 0 then pcAt s.rip 176 else pcAt s.rip 163 := rfl
  by_cases zero : u.regs.rax = 0
  · rw [if_pos zero] at start
    obtain ⟨_, _, _, restored, mem⟩ := idle_return (s := s) (u := v)
      start loans.sp live loans.stable.image loans.outside loans.header.text loans.header.registers
      loans.stable.saved loans.valid
    obtain ⟨stores,image,pcEnd⟩ := idle_segment_exact (s := s) (u := v)
      start live loans.stable.image loans.outside loans.header.text
    have final := idle_step v live
    have sp : (idleWritten v).regs.rsp = s.regs.rsp-264 := by rw [final]; exact loans.sp
    have active : (idleWritten v).ms = none := by rw [final]; exact live
    have saved : SavedFrame s (idleWritten v).mem := by
      rw [final];exact loans.stable.saved.header loans.header.registers _
    have ret := epilogue_segment_exact pcEnd sp active image loans.outside saved.link loans.valid
    refine ⟨_, _, run.append (stores.append ret), ?_, ?_, restored, mem.trans ?_⟩
    · rw [List.length_append, n]; change 3 + 12 ≤ 30; decide
    · intro o ho
      rcases List.mem_append.mp ho with head|tail
      · exact .inl (.inl ⟨(quiet o head).1,.inl (quiet o head).2⟩)
      rcases List.mem_append.mp tail with idle|last
      · exact .inr idle
      exact .inl (.inr (.inr ⟨idleWritten v,pcEnd,sp,active,last⟩))
    · rw [senderMemory, if_pos zero]; rfl
  · rw [if_neg zero] at start
    obtain ⟨trace, t, tail, k, safe, restored, mem⟩ := packet_return (s := s) (u := v)
      start live loans.sp loans.forward loans.stable loans.outside loans.packet fit loans.padding
      loans.target loans.valid
    refine ⟨_, t, run.append tail, ?_, ?_, restored, mem.trans ?_⟩
    · rw [List.length_append, n, k]
      have bound : padCount v.regs.r14 ≤ 7 :=
        (Discv5.ShellReceive.X86_64.Linux.event_words _ fit).2.2.1
      omega
    · intro o ho
      rcases List.mem_append.mp ho with head|tail
      · exact .inl (.inl ⟨(quiet o head).1,.inl (quiet o head).2⟩)
      exact .inl (safe o tail)
    · rw [senderMemory, if_neg zero]; rfl

end Discv5.ShellReceive.MacOS.X86_64
