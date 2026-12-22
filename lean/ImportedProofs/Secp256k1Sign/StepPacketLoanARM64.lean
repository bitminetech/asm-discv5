import ImportedProofs.Secp256k1Sign.StepPacketFrontARM64
import ImportedProofs.Secp256k1Sign.StepPacketChildARM64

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

variable {q : Ticket l d b i s} {a : Through q}
  {tr : Option ChildTrace} {final : Arm64.State} {rest : List InstructionObservation}


/-- Step's caller bytes must be disjoint from local writes and from
the exclusive regions granted to the decoder and the chosen handler. -/
structure StepLoan (q : Ticket l d b i s) (W : BitVec 64 → Prop) : Prop where
  copies : ∀ p, W p → OutsideCopies b id p
  stack : ∀ p, W p → 96 ≤ (p - (s.sp - 96)).toNat
  reset : ∀ p, W p → ∀ k < 24, p ≠ b.scratch+5472+BitVec.ofNat 64 k
  decoder : ∀ a : Through q, ∀ p, W p →
    Frozen a.front.landing (q.schedule a.u a.front.landing) p
  service : ∀ a : Through q, ∀ msg, Arrived l s a.t a.u a.v b i msg →
    ∃ g : Service b i msg (dispatchTo l msg.destination (decideRoute l a.v)),
      ServiceAccess l s g ∧ g.stepLoan W

variable {W : BitVec 64 → Prop}

theorem StepLoan.decoded (h : StepLoan q W) (a : Through q) (p : BitVec 64) (hp : W p) :
    a.v.mem.read8 p = s.mem.read8 p := by
  have keep := a.decode.keep _ (h.decoder a p hp)
  exact (read8_of_cell _ keep).trans (a.front.copies.step_frame p (h.copies p hp) (h.stack p hp)
    a.front.rights.read)

theorem StepLoan.finish (h : StepLoan q W) (a : Through q) :
    ∃ tr final, Completion l s a.t a.u a.v b i tr final ∧
      ∀ p, W p → final.mem.read8 p = s.mem.read8 p := by
  have rights := a.front.rights
  cases yes : reference i with
  | none =>
    have result := rights.discard a.front.copies a.decode yes
    refine ⟨_,_,.drop result,?_⟩
    rw [result.memory]
    exact h.decoded a
  | some msg =>
    have arrival := rights.arrive a.front.copies a.decode yes
    obtain ⟨g,access,free⟩ := h.service a msg arrival
    have station : Station l s g := ⟨arrival.site,arrival.frame,access⟩
    obtain ⟨_,_,done⟩ := station.complete
    refine ⟨_,_,.handle arrival g station done,?_⟩
    intro p hp
    rw [done.memory,done.report.step_frame free p hp]
    obtain ⟨_,_,_,_,_,mem,_⟩ := a.decode.selected.called yes l
    rw [mem,reset_outside _ _ _ (h.reset p hp)]
    exact h.decoded a p hp

end Discv5.OnDatagram.ARM64
