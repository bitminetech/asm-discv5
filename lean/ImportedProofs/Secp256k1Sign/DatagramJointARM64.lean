import ImportedProofs.Secp256k1Sign.DatagramRecordARM64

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

variable {j : Input} {s' : Arm64.State}
  {q : Ticket l d b i s} {w : Ticket l d b j s'}

variable {a : Through q} {c : Through w}
  {es fs : Option ChildTrace} {y z : Arm64.State}

theorem Coupled.logs (h : Coupled a c es fs y z) :
    ∃ rest, Logged a es y rest ∧ Logged c fs z rest := by
  cases h with
  | drop left right => exact ⟨_,.drop left,.drop right⟩
  | handle left right g h one two run run' _ _ tail =>
    have eq := congrArg (fun p : List InstructionObservation × List InstructionObservation => p.1 ++ p.2) tail
    refine ⟨_,.handle left g one run,?_⟩
    unfold exitTrace
    dsimp only at eq
    rw [eq]
    exact .handle right h two run'

/-- Events of the caller, both moves and the decoder. Handler events are
    related separately by the child policy in Coupled. -/
def Through.trace (a : Through q) (rest : List InstructionObservation) :=
  (a.localEvents,a.xs,a.ys,a.events,rest)

theorem Aligned.trace (h : Aligned a c) (rest : List InstructionObservation) :
    a.trace rest = c.trace rest := by
  unfold Through.trace Through.localEvents entryTrace dispatchTrace
  rw [h.front,h.route,h.last,h.endpoint,h.packet,h.decode]

theorem Ticket.joint (q : Ticket l d b i s) (w : Ticket l d b j s') (h : Comparable q w) :
    ∃ (a : Journey q) (c : Journey w) (rest : List InstructionObservation), Twin a c ∧
      Logged a.through a.child a.final rest ∧
      Logged c.through c.child c.final rest ∧
      a.through.trace rest = c.through.trace rest := by
  obtain ⟨a,c,both⟩ := q.pair w h
  obtain ⟨rest,left,right⟩ := both.after.logs
  exact ⟨a,c,rest,both,left,right,both.before.trace rest⟩

end Discv5.OnDatagram.ARM64
