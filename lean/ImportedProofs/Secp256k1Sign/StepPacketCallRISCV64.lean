import ImportedProofs.Secp256k1Sign.StepPacketResumeRISCV64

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

variable {base : BitVec 64} {size : Nat}

variable {P : BitVec 64 → Prop}

theorem StepHost.call {s₀ : CPU} {n : Nat} {params : Parameters} {runtime : Runtime params.layout params.ordinary}
    (h : StepHost runtime params.moves params.decoder params.place params.buffers i)
    (entered : Step.RISCV64.Entered runtime.link base params.buffers (.datagram i) size runtime.initial)
    (start : runtime.initial = Step.RISCV64.invoke runtime.link base (.datagram i) s₀)
    (loan : StepLoan (h.ticket entered) (Step.RISCV64.unread P s₀ n)) :
    let a := h.invocation (params := params) entered
    ∃ z rest, Verified a z rest ∧ Step.RISCV64.HandlerFrame P base (.datagram i) s₀ z.final n := by
  let a := h.invocation (params := params) entered
  obtain ⟨z,rest,verified,keep⟩ := a.step loan
  refine ⟨z,rest,verified,?_⟩
  have ret : WrapperReturnABI runtime.initial z.final := verified.abi.1
  change ∀ q, Step.RISCV64.unread P s₀ n q → z.final.mem.read8 q = runtime.initial.mem.read8 q at keep
  have entry := entered
  rw [start] at entry ret keep
  exact Step.RISCV64.resume_handler entry ret keep

end Discv5.OnDatagram.RISCV64
