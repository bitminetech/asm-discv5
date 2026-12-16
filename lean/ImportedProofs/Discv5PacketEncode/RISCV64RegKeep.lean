import ImportedProofs.Discv5PacketEncode.RISCV64Operands
import ImportedProofs.Discv5PacketEncode.Buffers
import Proofs.Discv5PacketEncodeRISCV64SeqCall

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Stable view savedGpr)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Machine} {linked : LinkedImage} {base : Address} {p : Placement}

open EthLibPacket.Networking.Discv5
variable {a : Authdata} {t u : Machine}

/-- Values kept live in nonvolatile registers between child calls. -/
structure BodyRegisters (s : Machine) (l : Layout) (i : Input) (a : Authdata) : Prop where
  head : s.regs.get? .x9 = some l.head
  dest : s.regs.get? .x18 = some l.dest
  key : s.regs.get? .x19 = some l.key
  message : s.regs.get? .x20 = some l.message.base
  out : s.regs.get? .x21 = some l.packet.base
  flag : s.regs.get? .x22 = some i.flag.toBitVec
  header : s.regs.get? .x23 = some (BitVec.ofNat 64 (clear i a).size)
  total : s.regs.get? .x24 = some (BitVec.ofNat 64 (resultBytes i a).size)

structure Preserved (s t : Machine) : Prop where
  head : t.regs.get? .x9 = s.regs.get? .x9
  dest : t.regs.get? .x18 = s.regs.get? .x18
  key : t.regs.get? .x19 = s.regs.get? .x19
  message : t.regs.get? .x20 = s.regs.get? .x20
  out : t.regs.get? .x21 = s.regs.get? .x21
  flag : t.regs.get? .x22 = s.regs.get? .x22
  header : t.regs.get? .x23 = s.regs.get? .x23
  total : t.regs.get? .x24 = s.regs.get? .x24

theorem Preserved.refl (s : Machine) : Preserved s s :=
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

theorem copy_preserved {p : Copy.RISCV64.Placement} {pc : Address} {trace}
    (effect : CopyEffect p pc s t trace) : Preserved s t :=
  ⟨effect.keep.protectedRegisters .x9 (by decide),
    effect.keep.protectedRegisters .x18 (by decide),
    effect.keep.protectedRegisters .x19 (by decide),
    effect.keep.protectedRegisters .x20 (by decide),
    effect.keep.protectedRegisters .x21 (by decide),
    effect.keep.protectedRegisters .x22 (by decide),
    effect.keep.protectedRegisters .x23 (by decide),
    effect.keep.protectedRegisters .x24 (by decide)⟩

theorem sequence_preserved {p : StoreBE.RISCV64.Placement} {pc : Discv5.Baseline.Address} {trace}
    (effect : SequenceEffect p pc s t trace) : Preserved s t :=
  ⟨effect.keep.protectedRegisters .x9 (by decide),
    effect.keep.protectedRegisters .x18 (by decide),
    effect.keep.protectedRegisters .x19 (by decide),
    effect.keep.protectedRegisters .x20 (by decide),
    effect.keep.protectedRegisters .x21 (by decide),
    effect.keep.protectedRegisters .x22 (by decide),
    effect.keep.protectedRegisters .x23 (by decide),
    effect.keep.protectedRegisters .x24 (by decide)⟩

end Discv5.PacketEncode.RISCV64
