import ImportedProofs.Secp256k1Sign.DatagramGateRISCV64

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

/-- The handler has its own peer schedule. The caller consumes a single
    schedule entry for the call instruction, then resumes its schedule. -/
def Runtime.resumeTick (r : Runtime layout ordinary) (tick : Nat) (cpu : CPU) :=
  r.handlerTick tick cpu + 1

inductive Completion (r : Runtime layout ordinary) (place : Bucket.RISCV64.Placement)
    (b : Buffers) (i : Input) (tick : Nat) (f : RegisterMachine) (cpu : CPU) :
    Option ChildTrace → RegisterMachine → CPU → Prop where
  | drop {k out} (result : Discarded r i tick f cpu k out) :
      Completion r place b i tick f cpu none out (exitState (decideRoute cpu))
  | handle {msg : Delivery} {k x es y out}
      (arrival : Arrived r place b i msg tick f cpu k x)
      (client : Service b i msg place x)
      (station : Station r (dispatchTo r.link r.initial.pc msg.destination (decideRoute cpu)) client)
      (done : CompletedService r (dispatchTo r.link r.initial.pc msg.destination (decideRoute cpu))
        client (r.resumeTick tick cpu) es y out) :
      Completion r place b i tick f cpu (some es) out
        (finishAt layout (dispatchTo r.link r.initial.pc msg.destination (decideRoute cpu)) client es y)

theorem Completion.result {tick cpu tr out final}
    (h : Completion r place b i tick f cpu tr out final) :
    (reference i).map Delivery.destination = tr.map ChildTrace.handler ∧
    (∃ k, r.routeRun tick f cpu k) ∧ WrapperReturnABI r.initial final ∧
    VirtualState layout out final ∧ (reference i = none → final.mem = cpu.mem) := by
  cases h with
  | drop path =>
    exact ⟨by rw [path.bad]; rfl,⟨_,path.route⟩,path.abi,path.final.mapped,fun _ => path.memory⟩
  | handle a _ _ done =>
    obtain ⟨_,_,finished⟩ := done.final
    refine ⟨?_,⟨_,a.route⟩,done.abi,finished.mapped,?_⟩
    · rw [a.selected,Option.map_some,Option.map_some,done.run.destination]
    · rw [a.selected]
      simp

theorem RouteAccess.finish (h : RouteAccess r place u v a plan)
    (front : FrontRun r p b i m n o z v t u xs ys) (path : Routed layout a plan ops events f w) :
    ∃ tr out final, Completion r place b i (r.statusTick t xs ys ops) f
      (returnedCPU layout (toDecoder r.link r.initial.pc u) w f) tr out final := by
  let cpu := returnedCPU layout (toDecoder r.link r.initial.pc u) w f
  cases selected : reference i with
  | none =>
    obtain ⟨_,_,bad⟩ := h.discard front path selected
    exact ⟨_,_,_,.drop bad⟩
  | some msg =>
    obtain ⟨_,_,arrival⟩ := h.arrive front path selected
    obtain ⟨client,station⟩ := h.station path arrival
    obtain ⟨_,_,_,done⟩ := station.complete (r.resumeTick (r.statusTick t xs ys ops) cpu)
    exact ⟨_,_,_,.handle arrival client station done⟩

theorem RouteAccess.complete (h : RouteAccess r place u v a plan)
    (front : FrontRun r p b i m n o z v t u xs ys) :
    ∃ ops events f w tr out final, Routed layout a plan ops events f w ∧
      Completion r place b i (r.statusTick t xs ys ops) f
        (returnedCPU layout (toDecoder r.link r.initial.pc u) w f) tr out final := by
  obtain ⟨w,_,f,_,ops,_,events,path,_⟩ := h.next.pair h.next
  obtain ⟨tr,out,final,done⟩ := h.finish front path
  exact ⟨ops,events,f,w,tr,out,final,path,done⟩

end Discv5.OnDatagram.RISCV64
