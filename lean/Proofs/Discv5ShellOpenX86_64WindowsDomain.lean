import Proofs.Discv5ShellOpenX86_64WindowsRollback

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

open Discv5.ShellClose.Windows (ResourceState cleanupOutcome)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellReceive.X86_64.Linux (lea load store)
variable {owner : Nat} {r : ResourceState} {old : Option UInt32}

set_option maxRecDepth 5000

open Discv5.Bucket.X86_64 (offset_in)

theorem contextSpan (e : Entry g ep s) : ReadsSpan s (s.regs.rsi + 8#64) 8 := by
  intro j hj
  refine .inr (.inr (.inl ?_))
  change (context s).Contains ((context s).base + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (e.regionsValid _ (by simp)) (by change 8 + j < 64; omega)

theorem familyBranch (e : Entry g ep s) (p : Path ep s c flags t (started ep) 49 n log) :
    ∃ u, Path ep s c flags u (started ep) (if family ep = 6 then 51 else 60) (n + 2) log ∧
      u.regs.r13 = t.regs.r13 := by
  let a := s.regs.rsi + 8#64
  have tag : t.mem.readSize .q a = (family ep).toBitVec := congrFun p.work.output Cell.tag
  let u := compared t (family ep).toBitVec 6 5
  have p50 : Path ep s c flags u (started ep) 50 (n + 1) log := by
    refine p.advance e 50 ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 8}) (.imm 6), 5⟩ rfl ?_
      (p.work.same (u := u) p.work.live rfl rfl rfl rfl rfl) (p.stride 50 5 rfl) ?_ ?_ rfl rfl
    · unfold a at tag
      simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.readOperand,
        u, compared, Ea.addr, Ea.offset, Regs.get, p.work.ctx, Cpu.readMem, tag, Value.trunc, Size.mask]
    · change Access.mk t.rip 5 (some (t.regs.rbp + 0#64 + 8#64, 8)) none = _
      rw [p.pc, BitVec.add_zero, p.work.ctx]; rfl
    · exact AccessWithin.readOnly (p := a) (n := 8) rfl rfl (contextSpan e)
  cases ep with
  | ipv4 addr port =>
    exact ⟨_, p50.branch e 60 .ne 55 2 true rfl
      (by unfold u; rw [Cc.eval, comparedZero]; rfl) rfl, rfl⟩
  | ipv6 addr port =>
    exact ⟨_, p50.branch e 51 .ne 55 2 false rfl
      (by unfold u; rw [Cc.eval, comparedZero]; rfl) rfl, rfl⟩

theorem chooseDomain (e : Entry g ep s) (p : Path ep s c flags t (started ep) 40 n log)
    (four : t.regs.rcx = 2) :
    ∃ u, Path ep s c flags u (started ep) 43 (n + 3) log ∧ u.regs.rcx = domain .windows ep := by
  let a := s.regs.rsi + 8#64
  have tag : t.mem.readSize .q a = (family ep).toBitVec := congrFun p.work.output Cell.tag
  let u := compared t (family ep).toBitVec 4 5
  have p41 : Path ep s c flags u (started ep) 41 (n + 1) log := by
    refine p.advance e 41 ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 8}) (.imm 4), 5⟩ rfl ?_
      (p.work.same (u := u) p.work.live rfl rfl rfl rfl rfl) (p.stride 41 5 rfl) ?_ ?_ rfl rfl
    · unfold a at tag
      simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.readOperand,
        u, compared, Ea.addr, Ea.offset, Regs.get, p.work.ctx, Cpu.readMem, tag, Value.trunc, Size.mask]
    · change Access.mk t.rip 5 (some (t.regs.rbp + 0#64 + 8#64, 8)) none = _
      rw [p.pc, BitVec.add_zero, p.work.ctx]; rfl
    · exact AccessWithin.readOnly (p := a) (n := 8) rfl rfl (contextSpan e)
  cases ep with
  | ipv4 addr port =>
    have pass := p41.branch e 43 .e 5 2 true rfl
      (by unfold u; rw [Cc.eval, comparedZero]; rfl) rfl
    exact ⟨_, pass.weaken (by omega), four⟩
  | ipv6 addr port =>
    have six := p41.branch e 42 .e 5 2 false rfl
      (by unfold u; rw [Cc.eval, comparedZero]; rfl) rfl
    have pass := six.move e 43 (.mov .d (.reg .rcx) (.imm 23)) 5 .rcx 23 rfl
      (moveImmediate _ six.work.live _ _ _ rfl)
    exact ⟨_, pass, rfl⟩

theorem clearProtocol (e : Entry g ep s) (p : Path ep s c flags t v 44 n log) :
    ∃ u, Path ep s c flags u v 45 (n + 1) log ∧ u.regs.r8 = 0 ∧
      u.regs.rcx = t.regs.rcx ∧ u.regs.rdx = t.regs.rdx := by
  let op : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
  let u := step op t
  have facts : u.ms = none ∧ u.regs.rsp = t.regs.rsp ∧ u.regs.rbx = t.regs.rbx ∧
      u.regs.rbp = t.regs.rbp ∧ u.regs.r12 = t.regs.r12 ∧ u.mem = t.mem ∧
      u.rip = t.rip + 3#64 ∧ u.regs.r8 = 0 ∧ u.regs.rcx = t.regs.rcx ∧ u.regs.rdx = t.regs.rdx := by
    simp [u, op, step, wellFormed2, Operand.isMem, Cpu.stopped, p.work.live, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get,
      Regs.set, Value.writeView, Value.trunc]
  obtain ⟨live, sp, src, ctx, event, mem, edge, rest⟩ := facts
  exact ⟨u, p.plain e 45 op rfl rfl live sp src ctx event mem
    (edge.trans (p.stride 45 3 rfl)) rfl rfl rfl rfl rfl, rest⟩

def socketLog (s : Cpu) (ep : UDPEndpoint) (c : Exchange) :=
  [entryReceipt s ep c .startup, entryReceipt s ep c .socket]

theorem socketCall (e : Entry g ep s) (bytes : StartupBytes s c flags)
    (version : c.replies.startup = .ok 0x202) :
    ∃ u, Path ep s c flags u (started ep) 46 38 (socketLog s ep c) (errorOf c.replies.socket) ∧
      u.regs.rax = returned c.replies none .socket := by
  obtain ⟨t, p⟩ := versionOK e bytes version
  have four := p.move e 40 (.mov .d (.reg .rcx) (.imm 2)) 5 .rcx 2 rfl
    (moveImmediate _ p.work.live _ _ _ rfl)
  obtain ⟨u, chosen, dom⟩ := chooseDomain e four rfl
  have kind := chosen.move e 44 (.mov .d (.reg .rdx) (.imm 2)) 5 .rdx 2 rfl
    (moveImmediate _ chosen.work.live _ _ _ rfl)
  obtain ⟨z, proto, zero, keep, udp⟩ := clearProtocol e kind
  have args : arguments (Site.socket.entered s z) .socket = request (scratch s) ep (allocated c.replies) .socket := by
    change Call.socket (z.regs.rcx.truncate 32) (z.regs.rdx.truncate 32) (z.regs.r8.truncate 32) = _
    change z.regs.rcx = u.regs.rcx at keep
    rw [keep, dom, udp, zero]
    rfl
  exact ⟨_, Path.issue .socket proto e args, rfl⟩

end Discv5.ShellOpen.X86_64.Windows
