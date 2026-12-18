import Proofs.Discv5ShellOpenX86_64LinuxScratch

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Operation → Val} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellReceive.X86_64.Linux (lea)
open Discv5.Bucket.X86_64 (offset_in)

theorem contextSpan (e : Entry g ep s) : ReadsSpan s (s.regs.rsi + 8#64) 8 := by
  intro j hj
  refine .inr (.inr (.inl ?_))
  change (context s).Contains ((context s).base + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (e.regionsValid _ (by simp)) (by change 8 + j < 64; omega)

theorem familyBranch (e : Entry g ep s) (p : Path ep s c flags t (initialized ep) 36 n log) :
    ∃ u, Path ep s c flags u (initialized ep) (if family ep = 6 then 38 else 48) (n + 2) log ∧
      u.regs.r13 = t.regs.r13 := by
  let a := s.regs.rsi + 8#64
  have tag : t.mem.readSize .q a = (family ep).toBitVec := congrFun p.work.output Cell.tag
  let u := compared t (family ep).toBitVec 6 5
  have p37 : Path ep s c flags u (initialized ep) 37 (n + 1) log := by
    refine p.advance e 37 ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 8}) (.imm 6), 5⟩ rfl ?_
      (p.work.same (u := u) p.work.live rfl rfl rfl rfl rfl) (p.stride 37 5 rfl) ?_ ?_ rfl rfl
    · unfold a at tag
      simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.readOperand,
        u, compared, Ea.addr, Ea.offset, Regs.get, p.work.ctx, Cpu.readMem, tag, Value.trunc, Size.mask]
    · change Access.mk t.rip 5 (some (t.regs.rbp + 0#64 + 8#64, 8)) none = _
      rw [p.pc, BitVec.add_zero, p.work.ctx]; rfl
    · exact AccessWithin.readOnly (p := a) (n := 8) rfl rfl (contextSpan e)
  cases ep with
  | ipv4 addr port =>
    exact ⟨_, p37.branch e 48 .ne 53 2 true rfl
      (by unfold u; rw [Cc.eval, comparedZero]; rfl) rfl, rfl⟩
  | ipv6 addr port =>
    exact ⟨_, p37.branch e 38 .ne 53 2 false rfl
      (by unfold u; rw [Cc.eval, comparedZero]; rfl) rfl, rfl⟩

theorem optionCall (e : Entry g ep s) (p38 : Path ep s c flags t v 38 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd) :
    ∃ u, Path ep s c flags u v 46 (n + 8) (log ++ [record s ep c .setOption]) ∧
      u.regs.r13 = (allocated c.replies).fd ∧ u.regs.rax = returned c.replies .setOption := by
  obtain ⟨u, p39, regs, stored⟩ := p38.storeDword e 39 132 0 rfl
  have p40 := p39.move e 40 (.mov .q (.reg .rdi) (.reg .r13)) 3 .rdi _ rfl
    (moveRegister _ p39.work.live _ _ _)
  have p41 := p40.move e 41 (.mov .d (.reg .rsi) (.imm 41)) 5 .rsi 41 rfl
    (moveImmediate _ p40.work.live _ _ _ rfl)
  have p42 := p41.move e 42 (.mov .d (.reg .rdx) (.imm 26)) 5 .rdx 26 rfl
    (moveImmediate _ p41.work.live _ _ _ rfl)
  have p43 := p42.move e 43 (lea .r10 .rsp 132) 8 .r10 _ rfl
    (moveAddress _ p42.work.live _ _ _ _)
  have p44 := p43.move e 44 (.mov .d (.reg .r8) (.imm 4)) 6 .r8 4 rfl
    (moveImmediate _ p43.work.live _ _ _ rfl)
  have p45 := p44.move e 45 (.mov .d (.reg .rax) (.imm 54)) 5 .rax 54 rfl
    (moveImmediate _ p44.work.live _ _ _ rfl)
  have handle : u.regs.r13 = (allocated c.replies).fd := by rw [regs, fd]
  refine ⟨_, p45.trap e .setOption 46 ?_, handle, rfl⟩
  change Call.setOption 54 u.regs.r13 41 26 (u.regs.rsp + 132#64) 4
    ((u.mem.readSize .d (u.regs.rsp + 132#64)).truncate 32) = _
  rw [handle, p39.work.stack, stored]
  rfl

end Discv5.ShellOpen.X86_64.Linux
