import ImportedProofs.Discv5SendWhoareyouX86_64.CopySchedule

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)

structure SavedArguments (original s : Cpu) : Prop where
  sp : s.regs.rsp = original.regs.rsp - 56#64
  ctx : s.regs.r15 = original.regs.rdi
  challenge : s.regs.rbx = original.regs.rsi
  input : s.regs.rbp = (inputBuffer original).base
  output : s.regs.r12 = (maskBuffer original).base

structure CopyLayout (original child : Cpu) (branch : Callee) : Prop where
  src : (Discv5.Copy.X86_64.source child) = discv5Region (copySource original branch)
  dst : (Discv5.Copy.X86_64.destination child) = discv5Region (copyTarget original branch)
  stack : child.regs.rsp = original.regs.rsp - 64#64

theorem called_stack {original s : Cpu} (stack : s.regs.rsp = original.regs.rsp - 56#64) (target : Val) :
    (called s target).regs.rsp = original.regs.rsp - 64#64 := by
  change s.regs.rsp - 8#64 = _
  rw [stack, BitVec.sub_sub]
  rfl

theorem header_call (original : Cpu) (live : original.ms = none) (copy : Val) :
    SavedArguments original (Fragment.header.run original) ∧
      CopyLayout original (called (Fragment.header.run original) copy) .copyHeader := by
  let pre := Fragment.header.run original
  obtain ⟨_, _, sp, ctx, challenge, input, output, dst, src, n⟩ := header_arguments original live
  have initSP : pre.regs.rsp = original.regs.rsp - 56#64 := sp
  have saved : SavedArguments original pre := by
    refine ⟨sp, ctx, challenge, input, ?_⟩
    change pre.regs.r12 = original.regs.rdi + 11096#64
    rw [show pre.regs.r12 = original.regs.rdi + 11016#64 + 80#64 from output, BitVec.add_assoc]
    rfl
  refine ⟨saved, ⟨?_, ?_, called_stack initSP copy⟩⟩
  · change Discv5.Baseline.Region.mk pre.regs.rsi pre.regs.rdx.toNat =
      ⟨original.regs.rsi + 88#64, 47⟩
    rw [show pre.regs.rsi = original.regs.rsi + 88#64 from src, show pre.regs.rdx = 47#64 from n]
    rfl
  · change Discv5.Baseline.Region.mk pre.regs.rdi pre.regs.rdx.toNat =
      ⟨original.regs.rdi + 11040#64, 47⟩
    rw [show pre.regs.rdi = original.regs.rdi + 11016#64 + 24#64 from dst,
      show pre.regs.rdx = 47#64 from n, BitVec.add_assoc]
    rfl

theorem mask_call {original s : Cpu} (kept : SavedArguments original s) (live : s.ms = none) (ctr : Val) :
    MaskLayout original (called (Fragment.mask.run s) ctr) := by
  let pre := Fragment.mask.run s
  obtain ⟨_, _, _, sp, key, iv, input, output⟩ := mask_arguments s live
  exact ⟨called_stack ((show pre.regs.rsp = s.regs.rsp from sp).trans kept.sp) ctr,
    key.trans kept.challenge, iv.trans (congrArg (· + 72#64) kept.challenge),
    input.trans kept.input, output.trans kept.output⟩

theorem iv_call {original s : Cpu} (kept : SavedArguments original s) (live : s.ms = none) (copy : Val) :
    CopyLayout original (called (Fragment.iv.run s) copy) .copyIV := by
  let pre := Fragment.iv.run s
  obtain ⟨_, _, sp, _, dst, src, n⟩ := iv_arguments s live
  refine ⟨?_, ?_, called_stack ((show pre.regs.rsp = s.regs.rsp from sp).trans kept.sp) copy⟩
  · change Discv5.Baseline.Region.mk pre.regs.rsi pre.regs.rdx.toNat =
      ⟨original.regs.rsi + 72#64, 16⟩
    rw [show pre.regs.rsi = s.regs.rbx + 72#64 from src, kept.challenge,
      show pre.regs.rdx = 16#64 from n]
    rfl
  · change Discv5.Baseline.Region.mk pre.regs.rdi pre.regs.rdx.toNat =
      ⟨original.regs.rdi + 6800#64, 16⟩
    rw [show pre.regs.rdi = s.regs.r15 + 6776#64 + 24#64 from dst, kept.ctx,
      show pre.regs.rdx = 16#64 from n, BitVec.add_assoc]
    rfl

theorem masked_call {original s : Cpu} (kept : SavedArguments original s) (live : s.ms = none)
    (append : s.regs.rax = original.regs.rdi + 6816#64) (copy : Val) :
    CopyLayout original (called (Fragment.masked.run s) copy) .copyMasked := by
  let pre := Fragment.masked.run s
  obtain ⟨_, _, _, sp, dst, src, n⟩ := masked_arguments s live
  refine ⟨?_, ?_, called_stack ((show pre.regs.rsp = s.regs.rsp from sp).trans kept.sp) copy⟩
  · change Discv5.Baseline.Region.mk pre.regs.rsi pre.regs.rdx.toNat =
      ⟨original.regs.rdi + 11120#64, 47⟩
    rw [show pre.regs.rsi = s.regs.r12 + 24#64 from src, kept.output, show pre.regs.rdx = 47#64 from n]
    change Discv5.Baseline.Region.mk (original.regs.rdi + 11096#64 + 24#64) 47 =
      ⟨original.regs.rdi + 11120#64, 47⟩
    rw [BitVec.add_assoc]
    rfl
  · change Discv5.Baseline.Region.mk pre.regs.rdi pre.regs.rdx.toNat =
      ⟨original.regs.rdi + 6816#64, 47⟩
    rw [show pre.regs.rdi = s.regs.rax from dst, append, show pre.regs.rdx = 47#64 from n]
    rfl

theorem queue_call {original s : Cpu} (kept : SavedArguments original s) (live : s.ms = none) (send : Val)
    (count : (called (Fragment.send.run s) send).mem.readSize .q (original.regs.rdi + 6792#64) = 63#64) :
    SendLayout original (called (Fragment.send.run s) send) := by
  let pre := Fragment.send.run s
  obtain ⟨_, _, _, sp, ctx, endpoint⟩ := send_arguments s live
  refine ⟨called_stack ((show pre.regs.rsp = s.regs.rsp from sp).trans kept.sp) send,
    ctx.trans kept.ctx, endpoint.trans (congrArg (· + 32#64) kept.challenge), ?_⟩
  change ((called pre send).mem.readSize .q (pre.regs.rdi + 6776#64 + 16#64)).toNat = 63
  rw [show pre.regs.rdi = s.regs.r15 from ctx, kept.ctx, BitVec.add_assoc]
  exact congrArg BitVec.toNat count

theorem SavedArguments.preserve {original s out : Cpu} (initial : SavedArguments original s)
    (sp : out.regs.rsp = s.regs.rsp)
    (stable : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR),
      out.regs.get r = s.regs.get r) :
    SavedArguments original out :=
  ⟨sp.trans initial.sp, (stable .r15 (by simp)).trans initial.ctx,
    (stable .rbx (by simp)).trans initial.challenge, (stable .rbp (by simp)).trans initial.input,
    (stable .r12 (by simp)).trans initial.output⟩

theorem SavedArguments.fragment {original s : Cpu} (kept : SavedArguments original s)
    (part : Fragment) (live : s.ms = none)
    (middle : part = .mask ∨ part = .iv ∨ part = .masked ∨ part = .send) :
    SavedArguments original (part.run s) := by
  obtain ⟨sp, ctx, slot, input, output⟩ := middle_preserves part s live middle
  exact ⟨sp.trans kept.sp, ctx.trans kept.ctx, slot.trans kept.challenge,
    input.trans kept.input, output.trans kept.output⟩

theorem SavedArguments.copy {original s out : Cpu} {copy : Val} (initial : SavedArguments original s)
    (stack : out.regs.rsp = s.regs.rsp)
    (keep : Discv5.Copy.X86_64.kept out = Discv5.Copy.X86_64.kept (called s copy)) :
    SavedArguments original out := by
  have same (r : GPR) (present : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR)) :
      out.regs.get r = s.regs.get r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl
    · have other := congrArg (fun cpu : Cpu => cpu.regs.get .rbx) keep
      exact other
    · have other := congrArg (fun cpu : Cpu => cpu.regs.get .rbp) keep
      exact other
    · have other := congrArg (fun cpu : Cpu => cpu.regs.get .r12) keep
      exact other
    · have other := congrArg (fun cpu : Cpu => cpu.regs.get .r13) keep
      exact other
    · have other := congrArg (fun cpu : Cpu => cpu.regs.get .r14) keep
      exact other
    · have other := congrArg (fun cpu : Cpu => cpu.regs.get .r15) keep
      exact other
  exact initial.preserve stack same

end Discv5.SendWhoareyou.X86_64
