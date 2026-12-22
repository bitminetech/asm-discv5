import ImportedProofs.Secp256k1Sign.DatagramCostARM64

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


/-- Retirements from the decoder return through the caller return.
    The child contributes its execution, without a postcondition. -/
inductive NativeEnd (l : LinkLayout) (s : Arm64.State) (b : Buffers) (i : Input)
    (v : Arm64.State) : Option ChildTrace → Arm64.State → List InstructionObservation → Prop where
  | drop (route : RouteRun l s.pc v)
      (exit : LocalRun l s.pc .exit (decideRoute l v)) :
      NativeEnd l s b i v none (runDecoded (block l .exit) (decideRoute l v)) []
  | handle {d₁ : Delivery} {es y}
      (route : RouteRun l s.pc v)
      (call : LocalRun l s.pc (.call d₁.destination.edge) (decideRoute l v))
      (h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l v)))
      (child : ChildRun h es y)
      (skip : ReturnPath l s.pc y d₁.destination)
      (ret : LocalRun l s.pc .exit (rejoin l d₁.destination y)) :
      NativeEnd l s b i v (some es)
        (finishAt l d₁.destination y)
        (exitTrace l d₁.destination y)

variable {q : Ticket l d b i s}

structure Execution (q : Ticket l d b i s) (t u : Arm64.State)
    (xs ys : List Copy.ARM64.Observation) (events : List InstructionObservation)
    (v : Arm64.State) (tr : Option ChildTrace) (final : Arm64.State) (rest : List InstructionObservation) : Prop where
  front : FrontRun l s.pc s t u
  first : Completed (toEndpoint l s) t xs
  second : Completed (toPayload l (normalized t)) u ys
  scheduled : ∃ a : Landing d l s.pc (s.sp-96) b i (toDecoder l u),
    a.entry.call.Scheduled (q.schedule u a) q.tick events v
  result : NativeEnd l s b i v tr final rest

def Through.ran (a : Through q) (tr : Option ChildTrace) (final : Arm64.State)
    (rest : List InstructionObservation) :=
  Execution q a.t a.u a.xs a.ys a.events a.v tr final rest

/-- Keep the actual child return state for the epilogue observations. -/
inductive Logged (a : Through q) : Option ChildTrace → Arm64.State → List InstructionObservation → Prop where
  | drop (result : Discarded l s a.t a.u a.v i) :
      Logged a none (runDecoded (block l .exit) (decideRoute l a.v)) []
  | handle {d₁ : Delivery} {es y}
      (arrival : Arrived l s a.t a.u a.v b i d₁)
      (h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)))
      (station : Station l s h)
      (done : CompletedService l s h es y) :
      Logged a (some es)
        (finishAt l d₁.destination y)
        (exitTrace l d₁.destination y)

variable {a : Through q} {tr : Option ChildTrace} {final : Arm64.State}
  {rest : List InstructionObservation}

theorem Logged.completion (log : Logged a tr final rest) :
    Completion l s a.t a.u a.v b i tr final := by
  cases log with
  | drop h => exact .drop h
  | handle arr h station run => exact .handle arr h station run

theorem Logged.ran (log : Logged a tr final rest) :
    a.ran tr final rest := by
  refine ⟨log.completion.result.2.1,a.front.copies.first,a.front.copies.second,
    ⟨a.front.landing,a.decode.run.ran⟩,?_⟩
  cases log with
  | drop h => exact .drop h.route h.exit
  | handle arr h _ run => exact .handle arr.route arr.call h run.run run.path run.exit

end Discv5.OnDatagram.ARM64
