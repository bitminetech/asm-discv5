import Proofs.Discv5ShellOpenX86_64MacOSSimple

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
set_option maxHeartbeats 1000000

theorem clearStep (e : Entry g ep s) (p : Path ep s c flags t v 12 n log) :
    ∃ u, Path ep s c flags u v 13 (n + 1) log ∧ u.regs.rax = 0 := by
  let u := step clearStatus t
  have facts : u.ms = none ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.rbx = t.regs.rbx ∧
      u.regs.rbp = t.regs.rbp ∧ u.regs.r12 = t.regs.r12 ∧ u.mem = t.mem ∧
      u.rip = pcAt s.rip 13 ∧ u.regs.rax = 0 := by
    simp [u, clearStatus, step, wellFormed2, Operand.isMem, Cpu.stopped, p.work.live, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get,
      Regs.set, Value.writeView, Value.trunc]
    rw [p.pc]
    change s.rip + 43#64 + 2#64 = s.rip + 45#64
    rw [BitVec.add_assoc]; rfl
  obtain ⟨live, sp, src, ctx, event, mem, edge, zero⟩ := facts
  exact ⟨u, p.plain e 13 clearStatus rfl rfl live sp src ctx event mem edge rfl rfl rfl rfl rfl, zero⟩

theorem header (e : Entry g ep s) (c : Exchange) (flags : Clobbers) :
    ∃ t, Path ep s c flags t (putCell (initialized ep) .tag (inspect s (savedEvent s) .tag)) 20 10 [] := by
  have p10 := start e c flags
  have p11 := p10.storeCell e 11 .size .r12 0 (.imm 56) 8 56 rfl rfl rfl
    rfl
    (by change (savedEvent s).regs.r12 + 0#64 = _; rw [p10.work.event]; rfl)
    rfl rfl rfl rfl rfl rfl
  have p12 := p11.storeCell e 12 .kind .r12 8 (.imm 6) 9 6 rfl rfl rfl
    rfl
    (congrArg (· + _) p11.work.event)
    rfl rfl rfl rfl rfl rfl
  obtain ⟨u, p13, zero⟩ := clearStep e p12
  have p14 := p13.storeCell e 14 .error .r12 16 (.reg .rax) 5 0 rfl rfl rfl
    (by change u.regs.rax &&& BitVec.allOnes 64 = 0; rw [BitVec.and_allOnes, zero])
    (congrArg (· + _) p13.work.event)
    rfl rfl rfl rfl rfl rfl
  have p15 := p14.storeCell e 15 .port .r12 24 (.reg .rax) 5 0 rfl rfl rfl
    (by change u.regs.rax &&& BitVec.allOnes 64 = 0; rw [BitVec.and_allOnes, zero])
    (congrArg (· + _) p14.work.event)
    rfl rfl rfl rfl rfl rfl
  have p16 := p15.storeCell e 16 .family .r12 32 (.reg .rax) 5 0 rfl rfl rfl
    (by change u.regs.rax &&& BitVec.allOnes 64 = 0; rw [BitVec.and_allOnes, zero])
    (congrArg (· + _) p15.work.event)
    rfl rfl rfl rfl rfl rfl
  have p17 := p16.storeCell e 17 .low .r12 40 (.reg .rax) 5 0 rfl rfl rfl
    (by change u.regs.rax &&& BitVec.allOnes 64 = 0; rw [BitVec.and_allOnes, zero])
    (congrArg (· + _) p16.work.event)
    rfl rfl rfl rfl rfl rfl
  have p18 := p17.storeCell e 18 .high .r12 48 (.reg .rax) 5 0 rfl rfl rfl
    (by change u.regs.rax &&& BitVec.allOnes 64 = 0; rw [BitVec.and_allOnes, zero])
    (congrArg (· + _) p17.work.event)
    rfl rfl rfl rfl rfl rfl
  have negative (m : Cpu) (live : m.ms = none) :
      step ⟨.mov .q (.reg .r13) (.imm (-1)),7⟩ m = moved m .r13 (-1) 7 := by
    simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.writeOperand,
      Cpu.readOperand, moved, Cpu.setReg, Value.writeView, Value.trunc, Size.mask]
  have mov := p18.move e 19 (.mov .q (.reg .r13) (.imm (-1))) 7 .r13 (-1) rfl (negative _ p18.work.live)
  have p19 := mov.storeCell e 20 .fd .rbp 0 (.reg .r13) 4 (-1) rfl rfl rfl
    (by change (-1#64) &&& BitVec.allOnes 64 = _; rw [BitVec.and_allOnes]; rfl)
    (congrArg (· + _) mov.work.ctx)
    rfl rfl rfl rfl rfl rfl
  have update {u : Cpu} {v : Surface} (p : Path ep s c flags u v 20 10 [])
      (eq : v = putCell (initialized ep) .tag (inspect s (savedEvent s) .tag)) :
      ∃ t, Path ep s c flags t (putCell (initialized ep) .tag (inspect s (savedEvent s) .tag)) 20 10 [] :=
    ⟨u, eq ▸ p⟩
  apply update p19
  funext i
  cases i <;> rfl

end Discv5.ShellOpen.X86_64.MacOS
