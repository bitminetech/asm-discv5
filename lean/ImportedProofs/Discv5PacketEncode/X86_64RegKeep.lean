import ImportedProofs.Discv5PacketEncode.X86_64Operands
import ImportedProofs.Discv5PacketEncode.Buffers
import Proofs.Discv5PacketEncodeX86_64SeqCall

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Cpu} {targets : Children} {calls : CallWords}

open EthLibPacket.Networking.Discv5
variable {a : Authdata} {t u : Cpu}

/-- Values kept live in nonvolatile registers between child calls. -/
structure BodyRegisters (s : Cpu) (l : Layout) (i : Input) : Prop where
  head : s.regs.rbx = l.head
  dest : s.regs.rbp = l.dest
  key : s.regs.r12 = l.key
  message : s.regs.r13 = l.message.base
  out : s.regs.r14 = l.packet.base
  flag : s.regs.r15 = i.flag.toBitVec

structure Preserved (s t : Cpu) : Prop where
  head : t.regs.rbx = s.regs.rbx
  dest : t.regs.rbp = s.regs.rbp
  key : t.regs.r12 = s.regs.r12
  message : t.regs.r13 = s.regs.r13
  out : t.regs.r14 = s.regs.r14
  flag : t.regs.r15 = s.regs.r15

theorem Preserved.refl (s : Cpu) : Preserved s s :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Preserved.trans (h : Preserved s t) (g : Preserved t u) : Preserved s u :=
  ⟨(g.head).trans h.head,
    (g.dest).trans h.dest,
    (g.key).trans h.key,
    (g.message).trans h.message,
    (g.out).trans h.out,
    (g.flag).trans h.flag⟩

theorem BodyRegisters.transport (live : BodyRegisters s l i) (h : Preserved s t) :
    BodyRegisters t l i :=
  ⟨h.head.trans live.head,
    h.dest.trans live.dest,
    h.key.trans live.key,
    h.message.trans live.message,
    h.out.trans live.out,
    h.flag.trans live.flag⟩

theorem body_registers (args : Operands s l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec) :
    BodyRegisters s l i := by
  obtain ⟨h,d,k,m,o,flag⟩ := args
  exact ⟨h,d,k,m,o,flag⟩

theorem copy_preserved {g : Copy.X86_64.Grants} {trace} (effect : CopyEffect g s t trace) : Preserved s t :=
  ⟨(by have h := congrArg (fun a : Cpu => a.regs.rbx) effect.keep; exact h),
    (by have h := congrArg (fun a : Cpu => a.regs.rbp) effect.keep; exact h),
    (by have h := congrArg (fun a : Cpu => a.regs.r12) effect.keep; exact h),
    (by have h := congrArg (fun a : Cpu => a.regs.r13) effect.keep; exact h),
    (by have h := congrArg (fun a : Cpu => a.regs.r14) effect.keep; exact h),
    (by have h := congrArg (fun a : Cpu => a.regs.r15) effect.keep; exact h)⟩

theorem sequence_preserved {pc : Discv5.Baseline.Address} {trace}
    (effect : SequenceEffect pc s t trace) : Preserved s t :=
  ⟨(by have h := congrArg (fun a : Regs => a.rbx) effect.keep; exact h),
    (by have h := congrArg (fun a : Regs => a.rbp) effect.keep; exact h),
    (by have h := congrArg (fun a : Regs => a.r12) effect.keep; exact h),
    (by have h := congrArg (fun a : Regs => a.r13) effect.keep; exact h),
    (by have h := congrArg (fun a : Regs => a.r14) effect.keep; exact h),
    (by have h := congrArg (fun a : Regs => a.r15) effect.keep; exact h)⟩

end Discv5.PacketEncode.X86_64
