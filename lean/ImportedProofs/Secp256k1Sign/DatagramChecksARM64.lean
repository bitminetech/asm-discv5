import ImportedProofs.Secp256k1Sign.DatagramInsideARM64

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

variable {q : Ticket l d b i s}


open Crypto.Baseline (CallAccess)
open Discv5.PacketDecode.ARM64 (decodeBudget)
open Discv5.Copy.ARM64 (Granted)

structure Checks (a : Through q) : Prop where
  first : ∀ e ∈ a.xs, Granted (toEndpoint l s) e
  second : ∀ e ∈ a.ys, Granted (toPayload l (normalized a.t)) e
  budgeted : a.events.length ≤ decodeBudget i.inbound
  access : ∀ e ∈ a.events, CallAccess a.front.landing.entry.call.scope (observedAccessEvent e)
  stable : ∀ addr, a.front.landing.entry.call.scope.protected addr →
    ¬a.front.landing.entry.call.scope.exclusive addr →
    a.v.mem.cells addr = (toDecoder l a.u).mem.cells addr

theorem Through.checks (a : Through q) : Checks a := by
  have h := a.front.copies
  have next := h.start.prepare h.first h.transfer
  obtain ⟨_,_,_,_,_,first,_⟩ := h.start.first.result h.first
  obtain ⟨_,_,_,_,_,second,_⟩ := next.next.result h.second
  exact ⟨first,second,a.decode.run.bounded,a.decode.run.safe,a.decode.run.kept⟩

end Discv5.OnDatagram.ARM64
