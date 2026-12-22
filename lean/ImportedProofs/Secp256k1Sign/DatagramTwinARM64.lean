import ImportedProofs.Secp256k1Sign.DatagramCoupledARM64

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
  {a : Landing d l s.pc (s.sp-96) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}

variable {j : Input} {s' : Arm64.State}
  {q : Ticket l d b i s} {w : Ticket l d b j s'}


def Journey.through (a : Journey q) : Through q :=
  ⟨a.t,a.u,a.xs,a.ys,a.front,a.events,a.v,a.decode⟩

structure Twin (a : Journey q) (c : Journey w) : Prop where
  before : Aligned a.through c.through
  after : Coupled a.through c.through a.child c.child a.final c.final

theorem Ticket.pair (q : Ticket l d b i s) (w : Ticket l d b j s') (pub : Comparable q w) :
    ∃ a : Journey q, ∃ c : Journey w, Twin a c := by
  obtain ⟨a,c,matched⟩ := q.together w pub.packet pub.pc pub.sp pub.back
  obtain ⟨es,fs,y,z,pair⟩ := pub.couple a c
  obtain ⟨left,right⟩ := pair.runs
  exact ⟨⟨a.t,a.u,a.xs,a.ys,a.front,a.events,a.v,a.decode,es,y,left⟩,
    ⟨c.t,c.u,c.xs,c.ys,c.front,c.events,c.v,c.decode,fs,z,right⟩,matched,pair⟩

theorem Twin.destination {a : Journey q} {c : Journey w} (h : Twin a c) :
    a.child.map ChildTrace.handler = c.child.map ChildTrace.handler := by
  rw [← a.done.result.1,← c.done.result.1]
  have same : ∀ {es fs y z},
      Coupled a.through c.through es fs y z →
      (reference i).map Delivery.destination = (reference j).map Delivery.destination := by
    intro es fs y z run
    cases run with
    | drop left right => rw [left.bad,right.bad]
    | handle left right _ _ _ _ _ _ _ eq _ =>
      rw [left.selected,right.selected,Option.map_some,Option.map_some,eq]
  exact same h.after

end Discv5.OnDatagram.ARM64
