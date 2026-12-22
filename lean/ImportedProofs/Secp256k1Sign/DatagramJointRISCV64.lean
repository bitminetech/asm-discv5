import ImportedProofs.Secp256k1Sign.DatagramRecordRISCV64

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

variable {a : Through q} {c : Through w}
  {es fs : Option ChildTrace} {out out' : RegisterMachine} {y z : CPU}

theorem Coupled.logs (h : Coupled a c es fs out out' y z) :
    ∃ rest, Logged a es out y rest ∧ Logged c fs out' z rest := by
  cases h with
  | drop left right => exact ⟨_,.drop left,.drop right⟩
  | handle left right g h one two run run' _ _ tail =>
    have eq := congrArg (fun p : List Access × List Access => p.1 ++ p.2) tail
    refine ⟨_,.handle left g one run,?_⟩
    unfold exitTrace
    dsimp only at eq
    rw [eq]
    exact .handle right h two run'

/-- Events of the caller, both moves and the decoder. Handler events are
    related separately by the child policy in Coupled. -/
noncomputable def Through.trace (a : Through q) (rest : List Access) :=
  (a.localEvents,a.xs,a.ys,a.events,rest)

theorem Aligned.trace (h : Aligned a c) (rest : List Access) :
    a.trace rest = c.trace rest := by
  unfold Through.trace Through.localEvents entryTrace dispatchTrace
  rw [h.front,h.route,h.last,h.endpoint,h.packet,h.decode]

theorem Ticket.joint (q : Ticket r p g place b i) (w : Ticket r' p g place b j) (h : Comparable q w) :
    ∃ (a : Journey q) (c : Journey w) (rest : List Access), Twin a c ∧
      Logged a.through a.child a.out a.final rest ∧
      Logged c.through c.child c.out c.final rest ∧
      a.through.trace rest = c.through.trace rest := by
  obtain ⟨a,c,both⟩ := q.pair w h
  obtain ⟨rest,left,right⟩ := both.after.logs
  exact ⟨a,c,rest,both,left,right,both.before.trace rest⟩

end Discv5.OnDatagram.RISCV64
