import ImportedProofs.Secp256k1Sign.DatagramCompletionRISCV64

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

open Discv5.RecordBuild.RISCV64 (wrapperObservations)

def lastEvents (l : LinkLayout) (base : Addr) (i : Input) (s : CPU) :=
  match nextBlock i with
  | .call edge => fetches l edge base
  | _ => wrapperObservations (decideRoute s) (block l .exit)

theorem last_public {x y : CPU} {j : Input}
    (left : Selected s.pc (frameSP s) b i t (decideRoute t))
    (right : Selected x.pc (frameSP x) b j y (decideRoute y))
    (same : OnDatagram.Public i j) (pc : s.pc = x.pc) (sp : frameSP s = frameSP x)
    (l : LinkLayout) : lastEvents l s.pc i t = lastEvents l x.pc j y := by
  have nxt := next_public same
  have ip : (decideRoute t).pc = (decideRoute y).pc := by rw [left.pc,right.pc,pc,nxt]
  have top : (decideRoute t).reg 2 = (decideRoute y).reg 2 := by rw [left.stack,right.stack,sp]
  have exit := Segment.public .exit l ip top
  unfold lastEvents
  rw [nxt,pc]
  unfold nextBlock
  cases reference j with
  | none => exact exit
  | some => rfl

end Discv5.OnDatagram.RISCV64
