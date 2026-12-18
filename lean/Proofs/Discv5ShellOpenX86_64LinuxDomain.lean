import Proofs.Discv5ShellOpenX86_64LinuxBranch

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Operation → Val} {i : Slot} {n : Nat} {log : List Receipt}

set_option maxRecDepth 5000

theorem chooseDomain (e : Entry g ep s) (c : Exchange) (flags : Operation → Val) :
    ∃ t, Path ep s c flags t (initialized ep) 29 19 [] ∧ t.regs.rdi = domain .linux ep := by
  obtain ⟨t, p22, tag⟩ := initializedPath e c flags
  have p23 := p22.move e 23 (.mov .d (.reg .r14) (.imm 97)) 6 .r14 97 rfl
    (moveImmediate _ p22.work.live _ _ _ rfl)
  have p24 := p23.move e 24 (.mov .d (.reg .rdi) (.imm 2)) 5 .rdi 2 rfl
    (moveImmediate _ p23.work.live _ _ _ rfl)
  have p25 := p24.compare e 25 4 4 rfl
  cases ep with
  | ipv4 addr port =>
    have p29 := p25.branch e 29 .e 15 2 true rfl
      (by rw [Cc.eval, comparedZero]; change decide (t.regs.rax = 4#64) = true; rw [tag]; rfl) rfl
    exact ⟨_, p29.weaken (by decide), rfl⟩
  | ipv6 addr port =>
    have p26 := p25.branch e 26 .e 15 2 false rfl
      (by rw [Cc.eval, comparedZero]; change decide (t.regs.rax = 4#64) = false; rw [tag]; rfl) rfl
    have p27 := p26.move e 27 (.mov .d (.reg .rdi) (.imm 10)) 5 .rdi 10 rfl
      (moveImmediate _ p26.work.live _ _ _ rfl)
    have p28 := p27.compare e 28 6 4 rfl
    have p29 := p28.branch e 29 .ne 211 6 false rfl
      (by rw [Cc.eval, comparedZero]; change (!decide (t.regs.rax = 6#64)) = false; rw [tag]; rfl) rfl
    exact ⟨_, p29, rfl⟩

theorem clearProtocol (e : Entry g ep s) (p : Path ep s c flags t v 30 n log) :
    ∃ u, Path ep s c flags u v 31 (n + 1) log ∧ u.regs.rdx = 0 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi := by
  let op : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  let u := step op t
  have facts : u.ms = none ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.rbx = t.regs.rbx ∧
      u.regs.rbp = t.regs.rbp ∧ u.regs.r12 = t.regs.r12 ∧ u.mem = t.mem ∧
      u.rip = t.rip + 2#64 ∧ u.regs.rdx = 0 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi := by
    simp [u, op, step, wellFormed2, Operand.isMem, Cpu.stopped, p.work.live, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get,
      Regs.set, Value.writeView, Value.trunc]
  obtain ⟨live, sp, src, ctx, event, mem, edge, rest⟩ := facts
  exact ⟨u, p.plain e 31 op rfl rfl live sp src ctx event mem
    (edge.trans (p.stride 31 2 rfl)) rfl rfl rfl rfl rfl, rest⟩

theorem socketArgs (e : Entry g ep s) (c : Exchange) (flags : Operation → Val) :
    ∃ t, Path ep s c flags t (initialized ep) 32 22 [] ∧
      arguments t .socket = request amd64 (scratch s) ep (allocated c.replies) .socket := by
  obtain ⟨t, p29, dom⟩ := chooseDomain e c flags
  have p30 := p29.move e 30 (.mov .d (.reg .rsi) (.imm 2)) 5 .rsi 2 rfl
    (moveImmediate _ p29.work.live _ _ _ rfl)
  obtain ⟨u, p31, protocol, arg0, arg1⟩ := clearProtocol e p30
  have p32 := p31.move e 32 (.mov .d (.reg .rax) (.imm 41)) 5 .rax 41 rfl
    (moveImmediate _ p31.work.live _ _ _ rfl)
  refine ⟨_, p32, ?_⟩
  change Call.socket 41 u.regs.rdi u.regs.rsi u.regs.rdx = _
  rw [protocol, arg0, arg1]
  change Call.socket 41 t.regs.rdi 2 0 = _
  rw [dom]; rfl

end Discv5.ShellOpen.X86_64.Linux
