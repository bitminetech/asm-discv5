import ImportedProofs.Discv5PacketEncode.ARM64Operands
import ImportedProofs.Discv5PacketEncode.Buffers
import Proofs.Discv5PacketEncodeARM64SeqCall

namespace Discv5.PacketEncode.ARM64
open Arm64
open Discv5.Bucket.ARM64 (pushed continuation slot stack)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : State} {targets : Children} {calls : CallWords}

open EthLibPacket.Networking.Discv5
variable {a : Authdata} {t u : State}

/-- Values kept live in nonvolatile registers between child calls. -/
structure BodyRegisters (s : State) (l : Layout) (i : Input) (a : Authdata) : Prop where
  head : s.readReg64 (.gpr 19) = l.head
  dest : s.readReg64 (.gpr 20) = l.dest
  key : s.readReg64 (.gpr 21) = l.key
  message : s.readReg64 (.gpr 22) = l.message.base
  out : s.readReg64 (.gpr 23) = l.packet.base
  flag : s.readReg64 (.gpr 24) = i.flag.toBitVec
  header : s.readReg64 (.gpr 25) = (BitVec.ofNat 64 (clear i a).size)
  total : s.readReg64 (.gpr 26) = (BitVec.ofNat 64 (resultBytes i a).size)

structure Preserved (s t : State) : Prop where
  head : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  dest : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  key : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  message : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  out : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  flag : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  header : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  total : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)

theorem Preserved.refl (s : State) : Preserved s s :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Preserved.trans (h : Preserved s t) (g : Preserved t u) : Preserved s u :=
  ⟨(g.head).trans h.head,
    (g.dest).trans h.dest,
    (g.key).trans h.key,
    (g.message).trans h.message,
    (g.out).trans h.out,
    (g.flag).trans h.flag,
    (g.header).trans h.header,
    (g.total).trans h.total⟩

theorem BodyRegisters.transport (live : BodyRegisters s l i a) (h : Preserved s t) :
    BodyRegisters t l i a :=
  ⟨h.head.trans live.head,
    h.dest.trans live.dest,
    h.key.trans live.key,
    h.message.trans live.message,
    h.out.trans live.out,
    h.flag.trans live.flag,
    h.header.trans live.header,
    h.total.trans live.total⟩

theorem body_registers (args : Operands s l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec)
    (sizes : WriteReady s (BitVec.ofNat 64 (clear i a).size) (BitVec.ofNat 64 (resultBytes i a).size)) :
    BodyRegisters s l i a := by
  obtain ⟨h,d,k,m,o,flag⟩ := args
  exact ⟨h,d,k,m,o,flag,sizes.1,sizes.2⟩

theorem copy_preserved {trace} (effect : CopyEffect s t trace) : Preserved s t :=
  ⟨(by have h := congrArg (fun a : State => a.readReg64 (.gpr 19)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 20)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 21)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 22)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 23)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 24)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 25)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 26)) effect.keep; exact h)⟩

theorem sequence_preserved {pc : Discv5.Baseline.Address} {trace}
    (effect : SequenceEffect pc s t trace) : Preserved s t :=
  ⟨(by have h := congrArg (fun a : State => a.readReg64 (.gpr 19)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 20)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 21)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 22)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 23)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 24)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 25)) effect.keep; exact h),
    (by have h := congrArg (fun a : State => a.readReg64 (.gpr 26)) effect.keep; exact h)⟩

end Discv5.PacketEncode.ARM64
