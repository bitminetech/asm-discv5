import Proofs.Discv5ShellOpenX86_64MacOSArguments

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellReceive.X86_64.Linux (lea)
open Discv5.Bucket.X86_64 (offset_in)

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellOpen.Linux (allocated)

variable {owner : Nat} {r : ResourceState}

theorem contextSpan (e : Entry g ep s) : ReadsSpan s (s.regs.rsi + 8#64) 8 := by
  intro j hj
  refine .inr (.inr (.inl ?_))
  change (context s).Contains ((context s).base + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (e.regionsValid _ (by simp)) (by change 8 + j < 64; omega)

theorem familyBranch (e : Entry g ep s) (p : Path ep s c flags t (initialized ep) 37 n log) :
    ∃ u, Path ep s c flags u (initialized ep) (if family ep = 6 then 39 else 48) (n + 2) log ∧
      u.regs.r13 = t.regs.r13 ∧ u.regs.r15 = t.regs.r15 := by
  let a := s.regs.rsi + 8#64
  have tag : t.mem.readSize .q a = (family ep).toBitVec := congrFun p.work.output Cell.tag
  let u := compared t (family ep).toBitVec 6 5
  have p38 : Path ep s c flags u (initialized ep) 38 (n + 1) log := by
    refine p.advance e 38 ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 8}) (.imm 6), 5⟩ rfl ?_
      (p.work.same (u := u) p.work.live rfl rfl rfl rfl rfl) (p.stride 38 5 rfl) ?_ ?_ rfl rfl (fun _ _ => rfl)
    · unfold a at tag
      simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.readOperand,
        u, compared, Ea.addr, Ea.offset, Regs.get, p.work.ctx, Cpu.readMem, tag, Value.trunc, Size.mask]
    · change Access.mk t.rip 5 (some (t.regs.rbp + 0#64 + 8#64, 8)) none = _
      rw [p.pc, BitVec.add_zero, p.work.ctx]; rfl
    · exact AccessWithin.readOnly (p := a) (n := 8) rfl rfl (contextSpan e)
  cases ep with
  | ipv4 addr port =>
    exact ⟨_, p38.branch e 48 .ne 47 2 true rfl
      (by unfold u; rw [Cc.eval, comparedZero]; rfl) rfl, rfl,rfl⟩
  | ipv6 addr port =>
    exact ⟨_, p38.branch e 39 .ne 47 2 false rfl
      (by unfold u; rw [Cc.eval, comparedZero]; rfl) rfl, rfl,rfl⟩

theorem optionCall (e : Entry g ep s) (p39 : Path ep s c flags t v 39 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd) (tls : TLS t) (unused : .setOption ∉ visited log) :
    ∃ u, Path ep s c flags u v 46 (n + 15) (log ++ [record s ep c .setOption]) ∧
      u.regs.r13 = (allocated c.replies).fd ∧ TLS u ∧
      u.regs.rax.truncate 32 = (returned c .setOption).truncate 32 ∧ Errno u = errno c .setOption := by
  obtain ⟨u, p40, regs, stored⟩ := p39.storeDword e 40 132 0 rfl
  have p41 := p40.move e 41 (.mov .d (.reg .rdi) (.reg .r13)) 3 .rdi _ rfl
    (descriptorArg _ p40.work.live)
  have p42 := p41.move e 42 (.mov .d (.reg .rsi) (.imm 41)) 5 .rsi 41 rfl
    (moveImmediate _ p41.work.live _ _ _ rfl)
  have p43 := p42.move e 43 (.mov .d (.reg .rdx) (.imm 27)) 5 .rdx 27 rfl
    (moveImmediate _ p42.work.live _ _ _ rfl)
  have p44 := p43.move e 44 (lea .rcx .rsp 132) 8 .rcx _ rfl
    (moveAddress _ p43.work.live _ _ _ _)
  have p45 := p44.move e 45 (.mov .d (.reg .r8) (.imm 4)) 6 .r8 4 rfl
    (moveImmediate _ p44.work.live _ _ _ rfl)
  have handle : u.regs.r13 = (allocated c.replies).fd := by rw [regs, fd]
  have saved : u.regs.r15 = host.tls := by rw [regs]; exact tls
  have args {m : Cpu} (w : Working s m v)
      (a : m.regs.rdi = (u.regs.r13.truncate 32).zeroExtend 64) (b : m.regs.rsi = 41)
      (d : m.regs.rdx = 27) (ptr : m.regs.rcx = u.regs.rsp + 132#64) (sz : m.regs.r8 = 4)
      (mem : m.mem = u.mem) : arguments (gate s m flags .setOption) .setOption = asked s ep c .setOption := by
    rw [arguments,gate_rdi,gate_rsi,gate_rdx,gate_rcx,gate_r8,a,b,d,ptr,sz,handle,p40.work.stack,
      gate_word e w flags .setOption 132 (by decide),mem,stored]
    simp [asked,request,scratch,BitVec.zeroExtend,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
  have call := p45.issue .setOption e unused (args p45.work rfl rfl rfl rfl rfl rfl)
  exact ⟨_,call,(gate_r13 s _ flags .setOption).trans handle,(gate_r15 s _ flags .setOption).trans saved,
    low _ _ _ _ _,readTLS _ _ _ _ _⟩

end Discv5.ShellOpen.X86_64.MacOS
