import ImportedProofs.Secp256k1Sign.DatagramSamePacket
import ImportedProofs.Secp256k1Sign.DatagramRouteTraceARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option maxRecDepth 52000
set_option maxHeartbeats 4800000

variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i j : Input} {s t : State}
  {g : Decoder}

theorem Continuation.same_packet {a : Landing g l base sp b i s}
    {c : Landing g l base sp b j t}
    {env other tick start} (h : Continuation a env tick) (k : Continuation c other start)
    (same : SamePacket i j) :
    ∃ x y events, Routed a env tick events x ∧ Routed c other start events y ∧
      routeEvents l x = routeEvents l y := by
  have pub := same.public
  cases i with
  | mk id fromA bytes =>
  cases j with
  | mk peer fromB datagram =>
  obtain ⟨rfl,rfl,_⟩ := same
  let second : DecodeEntry g (decodeSite l base b sp) ⟨id,fromA,bytes⟩ t :=
    ⟨c.entry.entry,c.entry.copyPlaced,c.entry.loadPlaced,c.entry.stack,c.entry.packet,
      c.entry.node,c.entry.header,c.entry.back⟩
  obtain ⟨x,y,tr,run,path⟩ := a.entry.pair second env other tick start
  have left := h.route run
  have right := k.route (events := tr) (t := y)
    ⟨path.ran,path.bounded,path.result,path.safe,path.kept⟩
  exact ⟨x,y,tr,left,right,(left.fields h).public (right.fields k) pub⟩

end Discv5.OnDatagram.ARM64
