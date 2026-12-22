import ImportedProofs.Secp256k1Sign.DatagramHandlersRISCV64
import ImportedProofs.Secp256k1Sign.DatagramRouteRunRISCV64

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

  {sp : Word} {msg : Delivery} {a : Landing g r.link r.initial.pc sp b i s m}
  {place : Bucket.RISCV64.Placement}

def HandlerMapping (layout : TranslatedMemory) (place : Bucket.RISCV64.Placement)
    (b : Buffers) :=
  ∀ j < 65536, let q := b.scratch + BitVec.ofNat 64 j
    layout.observed q ∧ layout.backing q = place.physical q

structure Entered (l : LinkLayout) (base sp : Word) (b : Buffers) (i : Input)
    (msg : Delivery) (place : Bucket.RISCV64.Placement) (v : RegisterMachine) : Prop where
  data : Delivered b i msg (PacketEncode.RISCV64.ramView place v)
  pc : v.regs.get? .PC = some (target l base msg.destination.edge)
  arg : v.regs.get? .x10 = some b.scratch
  context : v.regs.get? .x26 = some b.scratch
  stack : v.regs.get? .x2 = some sp
  back : v.regs.get? .x1 = some (resume base msg.destination)

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

theorem Routed.enter (p : Routed layout a plan ops events n t) (yes : reference i = some msg)
    (run : Running r o (decideRoute (returnedCPU layout s t n))) (tick : Nat)
    (mapping : HandlerMapping layout place b) :
    ∃ z, r.callRun tick o msg.destination.edge z ∧
      Running r z (dispatchTo r.link r.initial.pc msg.destination (decideRoute (returnedCPU layout s t n))) ∧
      Entered r.link r.initial.pc sp b i msg place z := by
  obtain ⟨z,call,h⟩ := p.selected.dispatch run tick yes
  obtain ⟨pc,arg,ctx,stack,back,_⟩ := p.selected.called yes r.link
  have view := h.mapped.regs
  refine ⟨z,call,h,Delivered.preserved a.valid (p.delivered msg yes) ?_,
    view.pc.trans (congrArg some pc),(reg_eq (view.gprs 10)).trans (congrArg some arg),
    (reg_eq (view.gprs 26)).trans (congrArg some ctx),
    (reg_eq (view.gprs 2)).trans (congrArg some stack),
    (reg_eq (view.gprs 1)).trans (congrArg some back)⟩
  intro j hj
  have eq := h.mapped.ram _ (mapping j hj).1
  rw [(mapping j hj).2] at eq
  exact eq

theorem Entered.returned {base : Word} (a : Entered l base sp b i msg place v)
    (h : OnPing.RISCV64.Returned v f) :
    f.regs.get? .PC = some (resume base msg.destination) ∧ f.regs.get? .x2 = some sp := by
  refine ⟨?_,h.sp.trans a.stack⟩
  rw [h.pc,LogDistance.RISCV64.link,a.back,Option.getD_some]

end Discv5.OnDatagram.RISCV64
