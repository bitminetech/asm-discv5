import ImportedProofs.Secp256k1Sign.DatagramCostX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.PacketDecode.X86_64 (NativeSchedule NativeEvent)

variable {d : PacketDecode.X86_64.Program} {A : Authority} {v : Cpu}
  {a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List NativeEvent}


/-- Retirements from the decoder return through the caller return.
    The child contributes its execution, without a postcondition. -/
inductive NativeEnd (A : Authority) (l : LinkLayout) (s : X86.Cpu) (b : Buffers) (i : Input)
    (v : X86.Cpu) : Option ChildTrace → X86.Cpu → List Crypto.X86_64.Event → Prop where
  | drop (route : RouteRun A l v)
      (exit : LocalRun A l .exit (decideRoute l v)) :
      NativeEnd A l s b i v none (execute (block l .exit) (decideRoute l v)) []
  | handle {d₁ : Delivery} {es y}
      (route : RouteRun A l v)
      (call : CallRun A l s.rip d₁.destination.edge (decideRoute l v))
      (h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l v)))
      (child : ChildRun h es y)
      (skip : ReturnPath A l y d₁.destination)
      (ret : LocalRun A l .exit (rejoin l d₁.destination y)) :
      NativeEnd A l s b i v (some es)
        (finishAt l d₁.destination y)
        (exitTrace l d₁.destination y)

variable {q : Ticket A l d b i f g s}

structure Execution (q : Ticket A l d b i f g s) (t u : X86.Cpu)
    (xs ys : List Observation) (events : List NativeEvent)
    (v : X86.Cpu) (tr : Option ChildTrace) (final : X86.Cpu) (rest : List Crypto.X86_64.Event) : Prop where
  front : FrontRun A l s.rip s t u
  first : Completed (toEndpoint l s) t xs
  second : Completed (toPayload l (normalized t)) u ys
  scheduled : ∃ a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u),
    a.entry.call.Scheduled (q.schedule u a) q.tick events v
  result : NativeEnd A l s b i v tr final rest

def Through.ran (a : Through q) (tr : Option ChildTrace) (final : X86.Cpu)
    (rest : List Crypto.X86_64.Event) :=
  Execution q a.t a.u a.xs a.ys a.events a.v tr final rest

/-- Keep the actual child return state for the epilogue observations. -/
inductive Logged (a : Through q) : Option ChildTrace → X86.Cpu → List Crypto.X86_64.Event → Prop where
  | drop (result : Discarded A l s a.t a.u a.v i) :
      Logged a none (execute (block l .exit) (decideRoute l a.v)) []
  | handle {d₁ : Delivery} {es y}
      (arrival : Arrived A l s a.t a.u a.v b i d₁)
      (h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)))
      (station : Station A l s h)
      (done : CompletedService A l s h es y) :
      Logged a (some es)
        (finishAt l d₁.destination y)
        (exitTrace l d₁.destination y)

variable {a : Through q} {tr : Option ChildTrace} {final : X86.Cpu}
  {rest : List Crypto.X86_64.Event}

theorem Logged.completion (log : Logged a tr final rest) :
    Completion A l s a.t a.u a.v b i tr final := by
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

end Discv5.OnDatagram.X86_64
