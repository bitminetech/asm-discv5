import ImportedProofs.Secp256k1Sign.DatagramCostRISCV64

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


/-- Retirements from the decoder return through the caller return.
    The child contributes its execution, without a postcondition. -/
inductive NativeEnd (r : Runtime layout ordinary) (place : Bucket.RISCV64.Placement) (b : Buffers) (i : Input)
    (tick : Nat) (f : RegisterMachine) (cpu : CPU) : Option ChildTrace → RegisterMachine → CPU → List Access → Prop where
  | drop {k out} (route : r.routeRun tick f cpu k)
      (exit : r.localRun (tick + r.width .status) k (decideRoute cpu) .exit out) :
      NativeEnd r place b i tick f cpu none out (exitState (decideRoute cpu)) []
  | handle {d₁ : Delivery} {k x out es y}
      (route : r.routeRun tick f cpu k)
      (call : r.callRun (r.handlerTick tick cpu) k d₁.destination.edge x)
      (h : Service b i d₁ place x)
      (child : ChildRun h es y)
      (suffixRun : ∃ n, r.returnPath (r.resumeTick tick cpu) y (h.exitCPU layout (dispatchTo r.link r.initial.pc d₁.destination (decideRoute cpu)) y es) n d₁.destination ∧
        r.localRun (r.exitTick (r.resumeTick tick cpu) d₁.destination) n
          (rejoin d₁.destination (h.exitCPU layout (dispatchTo r.link r.initial.pc d₁.destination (decideRoute cpu)) y es)) .exit out) :
      NativeEnd r place b i tick f cpu (some es) out
        (finishAt layout (dispatchTo r.link r.initial.pc d₁.destination (decideRoute cpu)) h es y)
        (exitTrace r.link d₁.destination (h.exitCPU layout (dispatchTo r.link r.initial.pc d₁.destination (decideRoute cpu)) y es))

variable {q : Ticket r p g place b i}

structure Execution (q : Ticket r p g place b i)
    (m n o z v : RegisterMachine) (t u : CPU)
    (xs ys : List Copy.RISCV64.Access) (ops : List instruction)
    (events : List PacketDecode.RISCV64.Observation) (f : RegisterMachine) (w : CPU)
    (tr : Option ChildTrace) (out : RegisterMachine) (final : CPU) (rest : List Access) : Prop where
  enter : r.phase 0 r.entered r.initial .entry .copyEndpoint m
  first : Call (target r.link r.initial.pc .copyEndpoint) m n xs
  middle : r.middle (r.familyTick xs) n t o
  second : Call (target r.link r.initial.pc .copyPacket) o z ys
  decoder : r.phase (r.decodeTick t xs ys) z u .decode .packetDecode v
  scheduled : PacketDecode.RISCV64.CompletedCall q.plan (g.borrow i (toDecoder r.link r.initial.pc u)) v ops f
  eventsAt : PacketDecode.RISCV64.Run q.plan g.image (g.borrow i (toDecoder r.link r.initial.pc u))
    i.inbound 0 v (g.borrow i (toDecoder r.link r.initial.pc u)) events ops.length f w
  result : NativeEnd r place b i (r.statusTick t xs ys ops) f
    (returnedCPU layout (toDecoder r.link r.initial.pc u) w f) tr out final rest

def Through.ran (a : Through q) (tr : Option ChildTrace) (out : RegisterMachine) (final : CPU)
    (rest : List Access) :=
  Execution q a.m a.n a.o a.z a.v a.t a.u a.xs a.ys a.ops a.events a.f a.w tr out final rest

/-- Keep the actual child return state for the epilogue observations. -/
inductive Logged (a : Through q) : Option ChildTrace → RegisterMachine → CPU → List Access → Prop where
  | drop {k out} (result : Discarded r i a.tick a.f a.cpu k out) :
      Logged a none out (exitState (decideRoute a.cpu)) []
  | handle {d₁ : Delivery} {k x out es y}
      (arrival : Arrived r place b i d₁ a.tick a.f a.cpu k x)
      (h : Service b i d₁ place x)
      (station : Station r (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) h)
      (done : CompletedService r (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) h (r.resumeTick a.tick a.cpu) es y out) :
      Logged a (some es) out
        (finishAt layout (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) h es y)
        (exitTrace r.link d₁.destination (h.exitCPU layout (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) y es))

variable {a : Through q} {tr : Option ChildTrace} {out : RegisterMachine} {final : CPU}
  {rest : List Access}

theorem Logged.completion (log : Logged a tr out final rest) :
    Completion r place b i a.tick a.f a.cpu tr out final := by
  cases log with
  | drop h => exact .drop h
  | handle arr h station run => exact .handle arr h station run

theorem Logged.ran (log : Logged a tr out final rest) :
    a.ran tr out final rest := by
  have front := a.front.front
  have full := a.decode.run.full
  refine ⟨front.stage.begin.opened,front.stage.first,front.stage.middle,front.second,front.decode,
    full.completed,full.recording,?_⟩
  cases log with
  | drop h => exact .drop h.route h.exit
  | handle arr h _ run => exact .handle arr.route arr.call h run.run run.native

end Discv5.OnDatagram.RISCV64
