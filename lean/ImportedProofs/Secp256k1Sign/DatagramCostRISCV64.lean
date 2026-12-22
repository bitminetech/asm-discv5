import ImportedProofs.Secp256k1Sign.DatagramWalk
import ImportedProofs.Secp256k1Sign.DatagramChecksRISCV64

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

noncomputable def Through.blocks (a : Through q) :=
  beforeCall (familyWord a.t) (a.cpu.reg 10) (flag (statusTest.step a.cpu)) (nextBlock i)

theorem Through.path (a : Through q) :
    a.blocks ++ afterCall (route i).destination = OnDatagram.path (route i) := by
  have front := a.front.front.copied.fields a.front.front.project
  have next := a.decode.fields a.front.rights.next
  exact branch_path front.family next.code next.dest

theorem Through.cost (a : Through q) :
    (a.blocks.flatMap (block r.link)).length +
      ((afterCall (route i).destination).flatMap (block r.link)).length ≤ 77 := by
  rw [← List.length_append,← List.flatMap_append,a.path]
  exact path_bound r.link (route i)

end Discv5.OnDatagram.RISCV64
