import ImportedProofs.Secp256k1Sign.DatagramStationRISCV64
import ImportedProofs.Secp256k1Sign.DatagramComposeRISCV64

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

structure Arrived (r : Runtime layout ordinary) (place : Bucket.RISCV64.Placement)
    (b : Buffers) (i : Input) (msg : Delivery) (tick : Nat)
    (f : RegisterMachine) (cpu : CPU) (k out : RegisterMachine) : Prop where
  selected : reference i = some msg
  route : r.routeRun tick f cpu k
  call : r.callRun (r.handlerTick tick cpu) k msg.destination.edge out
  site : Entered r.link r.initial.pc (frameSP r.initial) b i msg place out
  frame : ParentFrame r out (dispatchTo r.link r.initial.pc msg.destination (decideRoute cpu))

structure RouteAccess (r : Runtime layout ordinary) (place : Bucket.RISCV64.Placement)
    (u : CPU) (v : RegisterMachine)
    (a : Landing g r.link r.initial.pc (frameSP r.initial) b i (toDecoder r.link r.initial.pc u) v)
    (plan : Timeline g.layout g.ordinary) : Prop where
  next : Continuation layout a plan
  text : TextProtection r g plan
  frame : ∀ j < 104, let q := frameSP r.initial+BitVec.ofNat 64 j
    OutsideCopies b layout.backing q ∧ Frozen layout g plan q ∧
      ∀ k < 24, q ≠ b.scratch+5472+BitVec.ofNat 64 k
  even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1
  access : ∀ ops es f w, Decoded a.entry plan ops es f w → reference i ≠ none →
    SafeOperands (statusTest.step (returnedCPU layout (toDecoder r.link r.initial.pc u) w f)) .message
  mapping : HandlerMapping layout place b
  leave : ∀ ops es f w, Decoded a.entry plan ops es f w → reference i = none →
    SafeOperands (decideRoute (returnedCPU layout (toDecoder r.link r.initial.pc u) w f)) .exit
  handlers : ∀ ops es f w, Decoded a.entry plan ops es f w →
    let cpu := returnedCPU layout (toDecoder r.link r.initial.pc u) w f
    ∀ msg tick k out, Arrived r place b i msg tick f cpu k out →
      ∃ g : Service b i msg place out,
        ServiceAccess r (dispatchTo r.link r.initial.pc msg.destination (decideRoute cpu)) g

theorem RouteAccess.arrive (h : RouteAccess r place u v a plan)
    (front : FrontRun r p b i m n o z v t u xs ys)
    (path : Routed layout a plan ops events f w) (yes : reference i = some msg) :
    ∃ k out, Arrived r place b i msg (r.statusTick t xs ys ops) f
      (returnedCPU layout (toDecoder r.link r.initial.pc u) w f) k out := by
  obtain ⟨k,out,route,call,site,frame⟩ :=
    path.handoff front yes h.text h.frame (h.access _ _ _ _ path.run (by rw [yes]; simp)) h.mapping
  exact ⟨k,out,yes,route,call,site,frame⟩

theorem RouteAccess.station (h : RouteAccess r place u v a plan)
    (path : Routed layout a plan ops events f w) {tick : Nat} {k out : RegisterMachine}
    (arrival : Arrived r place b i msg tick f
      (returnedCPU layout (toDecoder r.link r.initial.pc u) w f) k out) :
    let cpu := returnedCPU layout (toDecoder r.link r.initial.pc u) w f
    ∃ g : Service b i msg place out,
      Station r (dispatchTo r.link r.initial.pc msg.destination (decideRoute cpu)) g := by
  obtain ⟨g,ok⟩ := h.handlers _ _ _ _ path.run _ _ _ _ arrival
  exact ⟨g,arrival.site,arrival.frame,ok⟩

structure Discarded (r : Runtime layout ordinary) (i : Input) (tick : Nat)
    (f : RegisterMachine) (cpu : CPU) (k out : RegisterMachine) : Prop where
  bad : reference i = none
  route : r.routeRun tick f cpu k
  exit : r.localRun (tick + r.width .status) k (decideRoute cpu) .exit out
  final : Running r out (exitState (decideRoute cpu))
  abi : WrapperReturnABI r.initial (exitState (decideRoute cpu))
  memory : (exitState (decideRoute cpu)).mem = cpu.mem

theorem RouteAccess.discard (h : RouteAccess r place u v a plan)
    (front : FrontRun r p b i m n o z v t u xs ys)
    (path : Routed layout a plan ops events f w) (bad : reference i = none) :
    ∃ k out, Discarded r i (r.statusTick t xs ys ops) f
      (returnedCPU layout (toDecoder r.link r.initial.pc u) w f) k out := by
  obtain ⟨k,out,route,exit,done,abi,mem⟩ := path.drop front bad h.text
    (fun j hj => ⟨(h.frame j hj).1,(h.frame j hj).2.1⟩) h.even (h.leave _ _ _ _ path.run bad)
  exact ⟨k,out,bad,route,exit,done,abi,mem⟩

end Discv5.OnDatagram.RISCV64
