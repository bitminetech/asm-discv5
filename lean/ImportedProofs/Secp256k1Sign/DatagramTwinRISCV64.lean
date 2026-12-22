import ImportedProofs.Secp256k1Sign.DatagramCoupledRISCV64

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
  {a : Landing g r.link r.initial.pc (frameSP r.initial) b i (toDecoder r.link r.initial.pc u) v}


variable {place : Bucket.RISCV64.Placement} {msg : Delivery}

variable {j : Input} {r' : Runtime layout ordinary}
  {q : Ticket r p g place b i} {w : Ticket r' p g place b j}


def Journey.through (a : Journey q) : Through q :=
  ⟨a.m,a.n,a.o,a.z,a.v,a.t,a.u,a.xs,a.ys,a.front,a.ops,a.events,a.f,a.w,a.decode⟩

structure Twin (a : Journey q) (c : Journey w) : Prop where
  before : Aligned a.through c.through
  after : Coupled a.through c.through a.child c.child a.out c.out a.final c.final

theorem Ticket.pair (q : Ticket r p g place b i) (w : Ticket r' p g place b j) (pub : Comparable q w) :
    ∃ a : Journey q, ∃ c : Journey w, Twin a c := by
  obtain ⟨a,c,matched⟩ := q.together w pub.packet pub.link pub.pc pub.sp
  obtain ⟨es,fs,out,out',y,z,pair⟩ := pub.couple a c
  obtain ⟨left,right⟩ := pair.runs
  exact ⟨⟨a.m,a.n,a.o,a.z,a.v,a.t,a.u,a.xs,a.ys,a.front,a.ops,a.events,a.f,a.w,a.decode,es,out,y,left⟩,
    ⟨c.m,c.n,c.o,c.z,c.v,c.t,c.u,c.xs,c.ys,c.front,c.ops,c.events,c.f,c.w,c.decode,fs,out',z,right⟩,matched,pair⟩

theorem Twin.destination {a : Journey q} {c : Journey w} (h : Twin a c) :
    a.child.map ChildTrace.handler = c.child.map ChildTrace.handler := by
  rw [← a.done.result.1,← c.done.result.1]
  have same : ∀ {es fs out out' y z},
      Coupled a.through c.through es fs out out' y z →
      (reference i).map Delivery.destination = (reference j).map Delivery.destination := by
    intro es fs out out' y z run
    cases run with
    | drop left right => rw [left.bad,right.bad]
    | handle left right _ _ _ _ _ _ _ eq _ =>
      rw [left.selected,right.selected,Option.map_some,Option.map_some,eq]
  exact same h.after

end Discv5.OnDatagram.RISCV64
