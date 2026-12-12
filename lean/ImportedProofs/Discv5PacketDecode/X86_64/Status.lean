import ImportedProofs.Discv5PacketDecode.X86_64.Epilogue

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open EthLibPacket.Networking.Discv5 (NodeId)

def jumpForward (offset : Val) (len : Nat) : Instr := ⟨.jmp (.rel offset), len⟩

theorem jump_forward_state (s : Cpu) (live : s.ms = none)
    {base site target offset : Val} {len : Nat}
    (pc : s.rip = base + site) (next : site + BitVec.ofNat 64 len + offset = target)
    (valid : canonical (base + target) = true) :
    step (jumpForward offset len) s = {s with rip := base + target} := by
  have address : s.rip + BitVec.ofNat 64 len + offset = base + target := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc site, next]
  simp [jumpForward, step, Cpu.stopped, live, Cpu.setRipChecked, address, valid]

set_option maxRecDepth 12000 in
theorem Entry.message_done {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 521#64) (live : s.ms = none) (images : Images p s) :
    Replay p.wrapper p.calls a s [(p.wrapper + 521#64, jumpForward 206 5, [])] {s with rip := p.wrapper + 732#64} := by
  have exactStep : step (jumpForward 206 5) s = {s with rip := p.wrapper + 732#64} :=
    jump_forward_state s live pc (by decide) (entry.code_at (offset := 732) (by decide)).1
  have ran := entry.replay_at pc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (show decode archiveTemplate 521 = some (jumpForward 206 5) by decide +kernel)
    live images (show localAccesses s (jumpForward 206 5) = some [] from rfl)
    (fun _ absent => by cases absent) (fun _ absent => by cases absent)
  rw [exactStep] at ran
  exact pc ▸ ran

set_option maxRecDepth 12000 in
theorem Entry.challenge_done {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 579#64) (live : s.ms = none) (images : Images p s) :
    Replay p.wrapper p.calls a s [(p.wrapper + 579#64, jumpForward 148 5, [])] {s with rip := p.wrapper + 732#64} := by
  have exactStep : step (jumpForward 148 5) s = {s with rip := p.wrapper + 732#64} :=
    jump_forward_state s live pc (by decide) (entry.code_at (offset := 732) (by decide)).1
  have ran := entry.replay_at pc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (show decode archiveTemplate 579 = some (jumpForward 148 5) by decide +kernel)
    live images (show localAccesses s (jumpForward 148 5) = some [] from rfl)
    (fun _ absent => by cases absent) (fun _ absent => by cases absent)
  rw [exactStep] at ran
  exact pc ▸ ran

set_option maxRecDepth 12000 in
theorem Entry.success_done {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 734#64) (live : s.ms = none) (images : Images p s) :
    Replay p.wrapper p.calls a s [(s.rip, jumpForward 5 2, [])] {s with rip := p.wrapper + 741#64} := by
  have exactStep : step (jumpForward 5 2) s = {s with rip := p.wrapper + 741#64} :=
    jump_forward_state s live pc (by decide) (entry.code_at (offset := 741) (by decide)).1
  have ran := entry.replay_at pc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (show decode archiveTemplate 734 = some (jumpForward 5 2) by decide +kernel)
    live images (show localAccesses s (jumpForward 5 2) = some [] from rfl)
    (fun _ absent => by cases absent) (fun _ absent => by cases absent)
  rw [exactStep] at ran
  exact ran

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def resultEvents (base : Val) (accepted : Bool) : List Event :=
  if accepted then [(base + 732#64, clearStatus, []), (base + 734#64, jumpForward 5 2, [])]
  else [(base + 736#64, setCount .rax 6, [])]

theorem clear_status_state (s : Cpu) (live : s.ms = none) :
    step clearStatus s = {s.undefBit.2 with
      regs := s.regs.set .rax 0
      rip := s.rip + 2#64
      flags := Flags.logic .d 0 s.undefBit.1 s.flags} := by
  simp [clearStatus, step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc, wellFormed2, Operand.isMem, Cpu.undefBit]

set_option maxRecDepth 12000 in
theorem Entry.success_status {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 732#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧ out.rip = p.wrapper + 741#64 ∧
      out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none ∧
      trace = resultEvents p.wrapper true := by
  have ran := entry.replay_at pc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (show decode archiveTemplate 732 = some clearStatus by decide +kernel)
    live images (show localAccesses s clearStatus = some [] from rfl)
    (fun _ absent => by cases absent) (fun _ absent => by cases absent)
  let cleared := step clearStatus s
  have effect := clear_status_state s live
  change cleared = _ at effect
  have atJump : cleared.rip = p.wrapper + 734#64 := by rw [effect, pc, BitVec.add_assoc]; rfl
  have running : cleared.ms = none := by rw [effect]; exact live
  have jumped := entry.success_done atJump running (entry.replay_images images ran)
  refine ⟨_, _, ran.append jumped, rfl, ?_, ?_, ?_, running, ?_⟩
  · simp [effect]
  · simp [effect, Regs.get_set_ne]
  · rw [effect]
    rfl
  · simp only [resultEvents, if_true, pc, atJump, List.cons_append, List.nil_append]

set_option maxRecDepth 12000 in
theorem Entry.failure_status {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 736#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧ out.rip = p.wrapper + 741#64 ∧
      out.regs.get .rax = 6#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none ∧
      trace = resultEvents p.wrapper false := by
  have ran := entry.replay_at pc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (show decode archiveTemplate 736 = some (setCount .rax 6) by decide +kernel)
    live images (show localAccesses s (setCount .rax 6) = some [] from rfl)
    (fun _ absent => by cases absent) (fun _ absent => by cases absent)
  refine ⟨_, _, ran, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [count_loaded, live, pc, BitVec.add_assoc, Regs.get_set_ne, resultEvents]
  decide

end Discv5.PacketDecode.X86_64
