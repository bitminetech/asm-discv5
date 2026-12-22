import ImportedProofs.Secp256k1Sign.DatagramArgumentsRISCV64
import ImportedProofs.Secp256k1Sign.DatagramLastTraceRISCV64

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

/-- Platform grants are required only at reachable call sites. -/
structure Ticket (r : Runtime layout ordinary) (p : Placement) (g : Decoder)
    (place : Bucket.RISCV64.Placement) (b : Buffers) (i : Input) where
  admission : Admitted r
  valid : i.Valid
  space : CopySpace b i layout.backing
  scratch : r.initial.reg 10 = b.scratch
  event : r.initial.reg 11 = b.event
  initial : Encoded b i r.initial.mem.read8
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

variable {q : Ticket r p g place b i}

theorem Ticket.open_run (q : Ticket r p g place b i) :
    ∃ m, OpenRun r p b i m := by
  obtain ⟨m,path,here⟩ := q.admission.enter
  exact ⟨m,path,here,⟨q.valid,q.space,q.scratch,q.event,q.initial,q.apart,q.endpoint,q.payload,
    here.mapped,q.ready _ path here⟩,q.ram,q.endpointText,q.payloadText⟩

theorem Ticket.stage (q : Ticket r p g place b i) (opened : OpenRun r p b i m)
    (first : Call (target r.link r.initial.pc .copyEndpoint) m n xs) :
    ∃ o t, StageRun r p b i m n o t xs := by
  obtain ⟨o,h⟩ := opened.stage first rfl (q.middle _ _ _ opened first) (q.grant _ _ _ opened first)
  exact ⟨o,_,h⟩

theorem Ticket.front (q : Ticket r p g place b i) (stage : StageRun r p b i m n o t xs)
    (second : Call (target r.link r.initial.pc .copyPacket) o z ys) :
    ∃ v u, FrontRun r p b i m n o z v t u xs ys := by
  obtain ⟨v,h⟩ := stage.front second rfl (q.decode _ _ _ _ _ _ _ stage second)
  exact ⟨v,_,h⟩

structure Arrival (q : Ticket r p g place b i) (m n o z v : RegisterMachine)
    (t u : CPU) (xs ys : List Copy.RISCV64.Access) : Prop where
  front : FrontRun r p b i m n o z v t u xs ys
  landing : Landing g r.link r.initial.pc (frameSP r.initial) b i (toDecoder r.link r.initial.pc u) v
  rights : RouteAccess r place u v landing q.plan

theorem Ticket.arrival (q : Ticket r p g place b i)
    (front : FrontRun r p b i m n o z v t u xs ys) :
    Arrival q m n o z v t u xs ys := by
  obtain ⟨host,env,load⟩ := q.load _ _ _ _ _ _ _ _ _ front
  have ctx : PacketDecode.RISCV64.Context g.layout g.ordinary g.placement g.image
      (g.borrow i (toDecoder r.link r.initial.pc u)) i.inbound i.node v :=
    ⟨front.copied.decoder (g := g) q.off q.state front.project q.link host,env,load⟩
  have h := front.land q.off q.state ctx
  exact ⟨front,h,q.route _ _ _ _ _ _ _ _ _ front h⟩

structure Journey (q : Ticket r p g place b i) where
  m : RegisterMachine
  n : RegisterMachine
  o : RegisterMachine
  z : RegisterMachine
  v : RegisterMachine
  t : CPU
  u : CPU
  xs : List Copy.RISCV64.Access
  ys : List Copy.RISCV64.Access
  front : Arrival q m n o z v t u xs ys
  ops : List instruction
  events : List PacketDecode.RISCV64.Observation
  f : RegisterMachine
  w : CPU
  decode : Routed layout front.landing q.plan ops events f w
  child : Option ChildTrace
  out : RegisterMachine
  final : CPU
  done : Completion r place b i (r.statusTick t xs ys ops) f
    (returnedCPU layout (toDecoder r.link r.initial.pc u) w f) child out final

theorem Ticket.complete (q : Ticket r p g place b i) :
    ∃ j : Journey q, j.xs.length = 226 ∧ j.ys.length = 7 * i.packet.size + 2 := by
  obtain ⟨m,h⟩ := q.open_run
  obtain ⟨n,_,xs,first,_,len⟩ := h.start.first.pair h.start.first
  obtain ⟨o,t,stage⟩ := q.stage h first
  obtain ⟨z,_,ys,second,_,len'⟩ := stage.prepared.next.pair stage.prepared.next
  obtain ⟨v,u,front⟩ := q.front stage second
  have a := q.arrival front
  obtain ⟨ops,events,f,w,tr,out,final,path,done⟩ := a.rights.complete front
  exact ⟨⟨m,n,o,z,v,t,u,xs,ys,a,ops,events,f,w,path,tr,out,final,done⟩,len,len'⟩

end Discv5.OnDatagram.RISCV64
