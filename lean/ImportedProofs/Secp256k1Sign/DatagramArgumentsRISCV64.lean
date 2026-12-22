import ImportedProofs.Secp256k1Sign.DatagramLoaderRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

open Discv5.PacketDecode.RISCV64 (Timeline ticks budget)
open Discv5.Reseed.RISCV64 (projectedMemory)
open Discv5.RecordChange.RISCV64 (exitState WrapperReturnABI)

variable {g : Decoder} {plan : Timeline g.layout g.ordinary} {ops : List instruction}
  {events : List PacketDecode.RISCV64.Observation} {v f : RegisterMachine} {u w : CPU}


variable {place : Bucket.RISCV64.Placement} {msg : Delivery}

theorem CopiedPacket.decoder (a : CopiedPacket layout l b i p s t m n o z xs ys)
    (off : ∀ j < 32, RecordChange.RISCV64.Outside s (b.scratch + BitVec.ofNat 64 j))
    (state : s.mem.read64 (b.scratch+8) = b.state)
    (post : u = projection layout z (toPayload l s.pc (normalized t)))
    (link : PacketDecode.RISCV64.linkedAddress g.image = target l s.pc .packetDecode)
    (host : PacketDecode.RISCV64.DatagramLoader g.image (g.borrow i (toDecoder l s.pc u)) i.inbound) :
    PacketDecode.RISCV64.Entry g.image (g.borrow i (toDecoder l s.pc u)) i.inbound i.node := by
  have h := a.start.prepare a.first a.project a.view a.entry
  have done := h.copied a.start a.first a.project a.second
  dsimp only at done
  rw [← post] at done
  obtain ⟨data,pc,_,ctx,packet⟩ := done
  have ptr : u.mem.read64 (b.scratch+8) = b.state := by
    rw [post]
    exact ((a.state off).word 8 (by decide)).trans state
  obtain ⟨ip,_,mem,_,_,src,node,_⟩ := handoff l s.pc b u pc ctx packet ptr
  refine host.entry (ip.trans link.symm) a.start.valid.wellFormed ?_ ?_
  · apply MessageDecrypt.RISCV64.child_encoded
    change Crypto.HMACSHA256.EncodedByteList (toDecoder l s.pc u).mem ((toDecoder l s.pc u).reg 10) i.inbound
    rw [mem,src]
    exact data.packet
  · intro k
    simp only [Decoder.borrow,MessageDecrypt.RISCV64.child_byte]
    change (toDecoder l s.pc u).mem.read8 ((toDecoder l s.pc u).reg 11 + BitVec.ofNat 64 k.val) = _
    rw [mem,node,post]
    have first := (a.start.first.project a.first a.start.view a.start.endpoint).1
    rw [← a.project] at first
    have last := (h.next.project a.second a.view a.start.payload).1
    exact a.start.space.node_value a.start.valid a.start.data first last k (by rw [h.memory])

end Discv5.OnDatagram.RISCV64
