import ImportedProofs.Secp256k1Sign.DatagramInsideRISCV64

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

variable {q : Ticket r p g place b i}


open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.PacketDecode.RISCV64 (SharedPreserved Safe changeable)

structure MoveSafe (p : Placement) (m n : RegisterMachine) (xs : List Copy.RISCV64.Access) : Prop where
  ram : RAMFrame p.ordinary m n
  read : ∀ a ∈ xs.filterMap Copy.RISCV64.Access.read,
    (Copy.RISCV64.input m).Contains a ∧ p.readable a
  write : ∀ a ∈ xs.filterMap Copy.RISCV64.Access.write,
    (Copy.RISCV64.output m).Contains a ∧ p.writable a

theorem MoveEntry.safe {c} (h : MoveEntry c p m) (run : Call c.pc m n xs) : MoveSafe p m n xs := by
  obtain ⟨_,_,_,_,ram,read,write⟩ := h.result run
  exact ⟨ram,read,write⟩

structure Checks (a : Through q) : Prop where
  first : MoveSafe p a.m a.n a.xs
  second : MoveSafe p a.o a.z a.ys
  budgeted : a.ops.length ≤ budget
  ram : RAMFrame (changeable q.plan a.ops.length) a.v a.f
  stable : SharedPreserved g.layout g.image (toDecoder r.link r.initial.pc a.u) i.inbound a.v a.f
  access : ∀ e ∈ a.events, Safe g.image (toDecoder r.link r.initial.pc a.u) i.inbound e

theorem Through.checks (a : Through q) : Checks a := by
  have front := a.front.front
  have ctx := a.front.landing.entry.context
  have full := a.decode.run.full
  have stable := full.shared ctx
  refine ⟨front.stage.begin.start.first.safe front.stage.first,front.stage.prepared.next.safe front.second,
    full.bounded ctx,full.frame,stable,?_⟩
  intro e inside
  have granted := full.recording.safe ctx e inside
  cases e <;> exact granted

end Discv5.OnDatagram.RISCV64
