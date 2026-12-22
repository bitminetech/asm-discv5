import ImportedProofs.Secp256k1Sign.DatagramLoaderARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


variable {d : Decoder} {v : State}

theorem CopiedPacket.decoder (a : CopiedPacket l b i s t u xs ys)
    (off : ∀ j < 32, 96 ≤ (b.scratch + BitVec.ofNat 64 j - (s.sp-96)).toNat)
    (state : s.mem.read64 (b.scratch+8) = b.state) (read : BlockAccess u .decode)
    (host : PacketDecode.ARM64.DatagramLoader (target l s.pc .packetDecode) d.copy d.ctr d.loadBE
      d.calls (toDecoder l u) i.inbound) :
    PacketDecode.ARM64.Entry (target l s.pc .packetDecode) d.copy d.ctr d.loadBE d.calls
      (toDecoder l u) i.inbound i.node := by
  have h := a.start.prepare a.first a.transfer
  obtain ⟨data,pc,_,live,ctx,packet⟩ := h.copied a.start a.first a.second
  have ptr := ((a.state off).word 8 (by decide)).trans state
  obtain ⟨ip,_,mem,_,ok,_,src,node,_⟩ := handoff l s.pc b u pc read ctx packet ptr
  refine host.entry ip (ok.trans live) (by change 1304 < 2^64; decide) a.start.valid.wellFormed ?_ ?_
  · rw [mem,src]
    exact data.packet
  · intro k
    rw [mem,node]
    exact a.start.space.node_value a.start.valid a.start.data
      (a.start.first.result a.first).1 (h.next.result a.second).1 k (by rw [h.memory])

end Discv5.OnDatagram.ARM64
