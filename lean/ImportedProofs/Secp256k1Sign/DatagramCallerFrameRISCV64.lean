import ImportedProofs.Secp256k1Sign.DatagramDropRISCV64
import ImportedProofs.Secp256k1Sign.DatagramTailRISCV64
import ImportedProofs.Secp256k1Sign.DatagramArrivalRISCV64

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

def ParentByte (r : Runtime layout ordinary) (q : Addr) :=
  (∃ j < 104, q = frameSP r.initial + BitVec.ofNat 64 j) ∨
  ∃ j < (bytes r.link).length, q = r.initial.pc + BitVec.ofNat 64 j

structure ParentFrame (r : Runtime layout ordinary) (m : RegisterMachine) (s : CPU) : Prop where
  here : Running r m s
  saved : Saved r.initial s

theorem Routed.handoff (h : Routed layout a plan ops events f w)
    (front : FrontRun r p b i m n o z v t u xs ys) (yes : reference i = some msg)
    (text : TextProtection r g plan)
    (frame : ∀ j < 104, let q := frameSP r.initial+BitVec.ofNat 64 j
      OutsideCopies b layout.backing q ∧ Frozen layout g plan q ∧
        ∀ k < 24, q ≠ b.scratch+5472+BitVec.ofNat 64 k)
    (access : SafeOperands (statusTest.step (returnedCPU layout (toDecoder r.link r.initial.pc u) w f)) .message)
    (mapping : HandlerMapping layout place b) :
    let cpu := returnedCPU layout (toDecoder r.link r.initial.pc u) w f
    let tick := r.statusTick t xs ys ops
    let last := dispatchTo r.link r.initial.pc msg.destination (decideRoute cpu)
    ∃ k out, r.routeRun tick f cpu k ∧ r.callRun (r.handlerTick tick cpu) k msg.destination.edge out ∧
      Entered r.link r.initial.pc (frameSP r.initial) b i msg place out ∧ ParentFrame r out last := by
  let cpu := returnedCPU layout (toDecoder r.link r.initial.pc u) w f
  have running := h.running front.here text
  obtain ⟨pc,_⟩ := h.run.returned
  obtain ⟨k,route,done⟩ := running.route (r.statusTick t xs ys ops) pc (fun _ => access)
  obtain ⟨out,call,ready,entry⟩ :=
    h.enter yes done (r.handlerTick (r.statusTick t xs ys ops) cpu) mapping
  obtain ⟨_,_,_,_,_,mem⟩ := h.selected.called yes r.link
  have keep := front.saved (fun j hj => (frame j hj).1)
  refine ⟨k,out,route,call,entry,ready,?_⟩
  intro j hj
  rw [mem,reset_outside _ _ _ (frame j hj).2.2]
  exact (h.keep front.here.mapped _ (frame j hj).2.1).trans (keep j hj)

end Discv5.OnDatagram.RISCV64
