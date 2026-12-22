import ImportedProofs.Secp256k1Sign.StepLaunchRISCV64
import Equal.Discv5OnDatagramRISCV64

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

/-- Machine grants for the datagram handler. Step supplies the two arguments
and the validity and encoding of the current event. -/
structure StepHost (r : Runtime layout ordinary) (p : Placement) (g : Decoder)
    (place : Bucket.RISCV64.Placement) (b : Buffers) (i : Input) where
  admission : Admitted r
  space : CopySpace b i layout.backing
  apart : ∀ q, source b i q → ∀ j < 104, q ≠ frameSP r.initial + BitVec.ofNat 64 j
  endpoint : MoveMapping layout p (endpointSite r.link r.initial b)
  payload : MoveMapping layout p (payloadSite r.link r.initial b i)
  ready : ∀ m, r.phase 0 r.entered r.initial .entry .copyEndpoint m →
    Running r m (toEndpoint r.link r.initial) → Entry p (target r.link r.initial.pc .copyEndpoint) m
  ram : p.ordinary = ordinary
  endpointText : TextApart r (endpointSite r.link r.initial b)
  payloadText : TextApart r (payloadSite r.link r.initial b i)
  middle : ∀ m n xs, OpenRun r p b i m → Call (target r.link r.initial.pc .copyEndpoint) m n xs →
    MiddleAccess (projection layout n (toEndpoint r.link r.initial))
  grant : ∀ m n xs, OpenRun r p b i m → Call (target r.link r.initial.pc .copyEndpoint) m n xs →
    ∀ o, Running r o (toPayload r.link r.initial.pc
      (normalized (projection layout n (toEndpoint r.link r.initial)))) →
    Entry p (target r.link r.initial.pc .copyPacket) o
  decode : ∀ m n o t xs z ys, StageRun r p b i m n o t xs →
    Call (target r.link r.initial.pc .copyPacket) o z ys →
    SafeOperands (projection layout z (toPayload r.link r.initial.pc (normalized t))) .decode
  off : ∀ j < 32, RecordChange.RISCV64.Outside r.initial (b.scratch + BitVec.ofNat 64 j)
  state : r.initial.mem.read64 (b.scratch+8) = b.state
  link : PacketDecode.RISCV64.linkedAddress g.image = target r.link r.initial.pc .packetDecode
  load : ∀ m n o z v t u xs ys, FrontRun r p b i m n o z v t u xs ys →
    let cpu := g.borrow i (toDecoder r.link r.initial.pc u)
    PacketDecode.RISCV64.DatagramLoader g.image cpu i.inbound ∧
      PacketDecode.RISCV64.Deployment g.layout g.ordinary g.placement g.image cpu i.inbound v ∧
      PacketDecode.RISCV64.LoadPlatform g.layout g.ordinary g.image cpu v
  plan : Timeline g.layout g.ordinary
  route : ∀ m n o z v t u xs ys, FrontRun r p b i m n o z v t u xs ys →
    ∀ a : Landing g r.link r.initial.pc (frameSP r.initial) b i (toDecoder r.link r.initial.pc u) v,
      RouteAccess r place u v a plan

variable {base : BitVec 64} {size : Nat}

def StepHost.ticket (h : StepHost r p g place b i)
    (entered : Step.RISCV64.Entered r.link base b (.datagram i) size r.initial) :
    Ticket r p g place b i := by
  have decoded : r.initial.reg 11 = b.event ∧ i.Valid ∧ Encoded b i r.initial.mem.read8 := by
    cases entered.data with
    | packet e v i0 => exact ⟨e,v,i0⟩
    | change _ _ _ w => cases w
  obtain ⟨e,v,i0⟩ := decoded
  exact ⟨h.admission,
    v,
    h.space,
    entered.work,
    e,
    i0,
    h.apart,
    h.endpoint,
    h.payload,
    h.ready,
    h.ram,
    h.endpointText,
    h.payloadText,
    h.middle,
    h.grant,
    h.decode,
    h.off,
    h.state,
    h.link,
    h.load,
    h.plan,
    h.route⟩

def StepHost.invocation {params : Parameters} {runtime : Runtime params.layout params.ordinary}
    (h : StepHost runtime params.moves params.decoder params.place params.buffers i)
    (entered : Step.RISCV64.Entered runtime.link base params.buffers (.datagram i) size runtime.initial) :
    Invocation params :=
  ⟨i, runtime, h.ticket entered⟩

end Discv5.OnDatagram.RISCV64
