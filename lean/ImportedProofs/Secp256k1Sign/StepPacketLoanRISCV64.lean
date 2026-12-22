import ImportedProofs.Secp256k1Sign.StepPacketFrontRISCV64
import ImportedProofs.Secp256k1Sign.StepPacketChildRISCV64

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

variable {q : Ticket r p g place b i} {a : Through q}
  {tr : Option ChildTrace} {out : RegisterMachine} {final : CPU} {rest : List Access}

/-- The caller retains the unconsumed bytes through copies, packet
decoding, scheduled peer writes and the selected service. -/
structure StepLoan (q : Ticket r p g place b i) (W : Addr → Prop) : Prop where
  copies : ∀ p, W p → OutsideCopies b layout.backing p
  stack : ∀ p, W p → RecordChange.RISCV64.Outside r.initial p
  reset : ∀ p, W p → ∀ k < 24, p ≠ b.scratch+5472+BitVec.ofNat 64 k
  decoder : ∀ p, W p → Frozen layout g q.plan p
  service : ∀ a : Through q, ∀ msg k out, Arrived r place b i msg a.tick a.f a.cpu k out →
    ∃ u : Service b i msg place out, ServiceAccess r
      (dispatchTo r.link r.initial.pc msg.destination (decideRoute a.cpu)) u ∧ u.stepLoan layout W

variable {W : Addr → Prop}

theorem StepLoan.decoded (h : StepLoan q W) (a : Through q) (p : Addr) (hp : W p) :
    a.cpu.mem.read8 p = r.initial.mem.read8 p :=
  (a.decode.keep a.front.front.here.mapped p (h.decoder p hp)).trans
    (a.front.front.step_frame p (h.copies p hp) (h.stack p hp))

theorem StepLoan.finish (h : StepLoan q W) (a : Through q) :
    ∃ tr out final, Completion r place b i a.tick a.f a.cpu tr out final ∧
      ∀ p, W p → final.mem.read8 p = r.initial.mem.read8 p := by
  have rights := a.front.rights
  cases yes : reference i with
  | none =>
    obtain ⟨_,_,bad⟩ := rights.discard a.front.front a.decode yes
    refine ⟨_,_,_,.drop bad,?_⟩
    rw [Through.cpu,bad.memory]
    exact h.decoded a
  | some msg =>
    obtain ⟨_,_,arrival⟩ := rights.arrive a.front.front a.decode yes
    obtain ⟨u,access,free⟩ := h.service a msg _ _ arrival
    have station : Station r _ u := ⟨arrival.site,arrival.frame,access⟩
    obtain ⟨_,_,_,done⟩ := station.complete (r.resumeTick a.tick a.cpu)
    refine ⟨_,_,_,.handle arrival u station done,?_⟩
    intro p hp
    rw [done.memory,done.report.step_frame arrival.frame free p hp]
    obtain ⟨_,_,_,_,_,mem⟩ := a.decode.selected.called yes r.link
    rw [mem,reset_outside _ _ _ (h.reset p hp)]
    exact h.decoded a p hp

end Discv5.OnDatagram.RISCV64
