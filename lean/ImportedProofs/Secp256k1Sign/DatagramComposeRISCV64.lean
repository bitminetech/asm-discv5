import ImportedProofs.Secp256k1Sign.DatagramSamePacket
import ImportedProofs.Secp256k1Sign.DatagramRouteTraceRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.PacketDecode.RISCV64 (Timeline budget)
set_option maxRecDepth 52000
set_option maxHeartbeats 4800000

variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i j : Input} {s t : CPU}
  {g : Decoder} {layout : TranslatedMemory} {m n : RegisterMachine}

theorem Continuation.same_packet {a : Landing g l base sp b i s m}
    {c : Landing g l base sp b j t n}
    {plan other} (h : Continuation layout a plan) (k : Continuation layout c other)
    (same : SamePacket i j) :
    ∃ u v x y ops more events, Routed layout a plan ops events x u ∧
      Routed layout c other more events y v ∧ ops.length = more.length ∧ ops.length ≤ budget ∧
      routeEvents l (returnedCPU layout s u x) = routeEvents l (returnedCPU layout t v y) := by
  have pub := same.public
  cases i with
  | mk id fromA bytes =>
  cases j with
  | mk peer fromB datagram =>
  obtain ⟨rfl,rfl,_⟩ := same
  let second : DecodeEntry g (decodeSite l base b sp) ⟨id,fromA,bytes⟩ t n :=
    ⟨c.entry.context,c.entry.pc,c.entry.stack,c.entry.packet,
      c.entry.node,c.entry.header,c.entry.back⟩
  obtain ⟨u,v,x,y,ops,more,tr,run,path,len,lim⟩ := a.entry.pair second plan other
  have left := h.route run
  have right := k.route (ops := more) (events := tr) (n := y) (t := v) ⟨path.full⟩
  exact ⟨u,v,x,y,ops,more,tr,left,right,len,lim,(left.fields h).public (right.fields k) l pub⟩

end Discv5.OnDatagram.RISCV64
