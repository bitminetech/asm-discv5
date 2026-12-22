import ImportedProofs.Secp256k1Sign.DatagramSamePacket
import ImportedProofs.Secp256k1Sign.DatagramRouteTraceX86_64

namespace Discv5.OnDatagram.X86_64

open X86 (Cpu)
open Discv5.PacketDecode.X86_64 (Program)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
set_option maxRecDepth 52000
set_option maxHeartbeats 4800000

variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i j : Input} {s t : Cpu}
  {g : Program}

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
    ⟨c.entry.authority,c.entry.entry,c.entry.wrapper,c.entry.stack,c.entry.packet,
      c.entry.node,c.entry.header,c.entry.back⟩
  obtain ⟨x,y,tr,run,path⟩ := a.entry.pair second env other tick start
  have left := h.route run
  have right := k.route (events := tr) (t := y)
    ⟨path.ran,path.bounded,path.result⟩
  exact ⟨x,y,tr,left,right,(left.fields h).public (right.fields k) pub⟩

end Discv5.OnDatagram.X86_64
