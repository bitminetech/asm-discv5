import ImportedProofs.Secp256k1Sign.DatagramHandoffRISCV64
import Equal.Discv5PacketDecodeRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.PacketDecode.RISCV64

set_option maxRecDepth 55000
set_option maxHeartbeats 5400000

structure Decoder where
  layout : TranslatedMemory
  ordinary : Addr → Prop
  placement : Copy.RISCV64.Placement
  image : PacketDecode.RISCV64.LinkedImage

/-- Narrow the virtual permissions at the decoder boundary. The native machine,
    registers and every byte still come from the caller. -/
noncomputable def Decoder.borrow (g : Decoder) (i : Input) (s : CPU) : CPU :=
  MessageDecrypt.RISCV64.childView (scope g.image s i.inbound.size) s

structure DecodeEntry (g : Decoder) (c : DecodeSite) (i : Input) (s : CPU) (m : RegisterMachine) : Prop where
  context : Context g.layout g.ordinary g.placement g.image (g.borrow i s) i.inbound i.node m
  pc : s.pc = c.pc
  stack : s.reg 2 = c.stack
  packet : s.reg 10 = c.packet
  node : s.reg 11 = c.node
  header : s.reg 12 = c.header
  back : s.reg 1 = c.back

variable {g : Decoder} {c : DecodeSite} {i : Input} {s t : CPU} {m n : RegisterMachine}

theorem decoder_entry (l : LinkLayout) (base : Word) (b : Buffers)
    (pc : s.pc = base+112) (ctx : s.reg 26 = b.scratch) (packet : s.reg 18 = b.scratch+8080)
    (state : s.mem.read64 (b.scratch+8) = b.state)
    (entry : Context g.layout g.ordinary g.placement g.image (g.borrow i (toDecoder l base s)) i.inbound i.node m) :
    DecodeEntry g (decodeSite l base b (s.reg 2)) i (toDecoder l base s) m := by
  obtain ⟨ip,back,_,sp,_,src,id,out⟩ := handoff l base b s pc ctx packet state
  exact ⟨entry,ip,sp,src,id,out,back⟩

structure Decoded (a : DecodeEntry g c i s m) (plan : Timeline g.layout g.ordinary)
    (ops : List instruction) (xs : List PacketDecode.RISCV64.Observation)
    (final : RegisterMachine) (out : CPU) : Prop where
  full : FullRun plan g.image (g.borrow i s) i.inbound i.node m ops final xs out

theorem DecodeEntry.pair (a : DecodeEntry g c i s m) (b : DecodeEntry g c i t n)
    (left right : Timeline g.layout g.ordinary) :
    ∃ u v x y ops more xs, Decoded a left ops xs x u ∧ Decoded b right more xs y v ∧
      ops.length = more.length ∧ ops.length ≤ budget := by
  obtain ⟨ops,x,xs,u,run⟩ := full_run a.context left
  obtain ⟨more,y,ys,v,path⟩ := full_run b.context right
  have same : places s = places t := by
    rw [places,places,a.stack,a.packet,a.node,a.header,b.stack,b.packet,b.node,b.header]
  have eq : xs = ys := by
    rw [run.expected,path.expected]
    change script g.image (places s) i.inbound i.node = script g.image (places t) i.inbound i.node
    rw [same]
  subst ys
  exact ⟨u,v,x,y,ops,more,xs,⟨run⟩,⟨path⟩,run.length.trans path.length.symm,run.bounded a.context⟩

variable {a : DecodeEntry g c i s m} {plan ops xs}

theorem Decoded.returned (run : Decoded a plan ops xs n t) :
    t.pc = c.back ∧ t.reg 2 = c.stack ∧ t.reg 26 = s.reg 26 ∧
    t.reg 10 = status i ∧ Flag c i t.mem := by
  obtain ⟨ip,sp,kept,res⟩ := run.full.result
  refine ⟨ip.trans a.back,sp.trans a.stack,kept 26 (by decide +kernel),?_⟩
  change (match PacketDecode.reference i.node i.packet with
    | none => t.reg 10 = 6#64
    | some h => t.reg 10 = 0#64 ∧ HeaderEncoding t.mem (s.reg 12) h) at res
  rw [← decode_status]
  cases spec : PacketDecode.reference i.node i.packet with
  | none =>
    rw [spec] at res
    refine ⟨res,?_⟩
    intro d deliver
    have h := ((delivery i d).mp deliver).1
    rw [spec] at h
    contradiction
  | some h =>
    rw [spec] at res
    obtain ⟨ok,encoded⟩ := res
    refine ⟨ok,?_⟩
    intro d deliver
    have same := Option.some.inj (spec.symm.trans ((delivery i d).mp deliver).1)
    rw [← same,← a.header]
    exact encoded.flag

end Discv5.OnDatagram.RISCV64
