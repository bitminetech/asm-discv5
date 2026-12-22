import ImportedProofs.Secp256k1Sign.DatagramCoupledX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.PacketDecode.X86_64 (NativeSchedule NativeEvent)

variable {d : PacketDecode.X86_64.Program} {A : Authority} {v : Cpu}
  {a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List NativeEvent}

variable {j : Input} {B : Authority} {f' g' : Grants} {s' : X86.Cpu}
  {q : Ticket A l d b i f g s} {w : Ticket B l d b j f' g' s'}


def Journey.through (a : Journey q) : Through q :=
  ⟨a.t,a.u,a.xs,a.ys,a.front,a.events,a.v,a.decode⟩

structure Twin (a : Journey q) (c : Journey w) : Prop where
  before : Aligned a.through c.through
  after : Coupled a.through c.through a.child c.child a.final c.final

theorem Ticket.pair (q : Ticket A l d b i f g s) (w : Ticket B l d b j f' g' s') (pub : Comparable q w) :
    ∃ a : Journey q, ∃ c : Journey w, Twin a c := by
  obtain ⟨a,c,matched⟩ := q.together w pub.packet pub.pc pub.sp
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

end Discv5.OnDatagram.X86_64
