import Proofs.Discv5ShellOpenX86_64MacOSBranch

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

set_option maxRecDepth 5000

theorem chooseDomain (e : Entry g ep s) (c : Exchange) (flags : Clobbers) (tls : c.tls = host.tls) :
    ∃ t, Path ep s c flags t (initialized ep) 31 29 [record s ep c .errnoAddress] ∧ t.regs.rdi = domain .macos ep ∧ TLS t := by
  obtain ⟨t, p24, tag,keep⟩ := initializedPath e c flags tls
  have p25 := p24.move e 25 (.mov .d (.reg .r14) (.imm 47)) 6 .r14 47 rfl
    (moveImmediate _ p24.work.live _ _ _ rfl)
  have p26 := p25.move e 26 (.mov .d (.reg .rdi) (.imm 2)) 5 .rdi 2 rfl
    (moveImmediate _ p25.work.live _ _ _ rfl)
  have p27 := p26.compare e 27 4 4 rfl
  cases ep with
  | ipv4 addr port =>
    have p31 := p27.branch e 31 .e 15 2 true rfl
      (by rw [Cc.eval, comparedZero]; change decide (t.regs.rax = 4#64) = true; rw [tag]; rfl) rfl
    exact ⟨_, p31.weaken (by decide), rfl, keep⟩
  | ipv6 addr port =>
    have p28 := p27.branch e 28 .e 15 2 false rfl
      (by rw [Cc.eval, comparedZero]; change decide (t.regs.rax = 4#64) = false; rw [tag]; rfl) rfl
    have p29 := p28.move e 29 (.mov .d (.reg .rdi) (.imm 30)) 5 .rdi 30 rfl
      (moveImmediate _ p28.work.live _ _ _ rfl)
    have p30 := p29.compare e 30 6 4 rfl
    have p31 := p30.branch e 31 .ne 178 6 false rfl
      (by rw [Cc.eval, comparedZero]; change (!decide (t.regs.rax = 6#64)) = false; rw [tag]; rfl) rfl
    exact ⟨_, p31, rfl, keep⟩

theorem clearProtocol (e : Entry g ep s) (p : Path ep s c flags t v 32 n log) :
    ∃ u, Path ep s c flags u v 33 (n + 1) log ∧ u.regs.rdx = 0 ∧
      u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.r15 = t.regs.r15 := by
  let op : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  let u := step op t
  have facts : u.ms = none ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.rbx = t.regs.rbx ∧
      u.regs.rbp = t.regs.rbp ∧ u.regs.r12 = t.regs.r12 ∧ u.mem = t.mem ∧
      u.rip = t.rip + 2#64 ∧ u.regs.rdx = 0 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rsi ∧ u.regs.r15 = t.regs.r15 := by
    simp [u, op, step, wellFormed2, Operand.isMem, Cpu.stopped, p.work.live, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get,
      Regs.set, Value.writeView, Value.trunc]
  obtain ⟨live, sp, src, ctx, event, mem, edge, rest⟩ := facts
  exact ⟨u, p.plain e 33 op rfl rfl live sp src ctx event mem
    (edge.trans (p.stride 33 2 rfl)) rfl rfl rfl rfl rfl, rest⟩

theorem socketArgs (e : Entry g ep s) (c : Exchange) (flags : Clobbers) (tls : c.tls = host.tls) :
    ∃ t, Path ep s c flags t (initialized ep) 33 31 [record s ep c .errnoAddress] ∧
      arguments (gate s t flags .socket) .socket = asked s ep c .socket ∧ TLS t := by
  obtain ⟨t, p31, dom, keep⟩ := chooseDomain e c flags tls
  have p32 := p31.move e 32 (.mov .d (.reg .rsi) (.imm 2)) 5 .rsi 2 rfl
    (moveImmediate _ p31.work.live _ _ _ rfl)
  obtain ⟨u, p33, protocol, arg0, arg1, saved⟩ := clearProtocol e p32
  refine ⟨_, p33, ?_, saved.trans keep⟩
  rw [arguments,gate_rdi,gate_rsi,gate_rdx,protocol,arg0,arg1]
  change Call.socket (t.regs.rdi.truncate 32) 2 0 = _
  rw [dom]; rfl

end Discv5.ShellOpen.X86_64.MacOS
