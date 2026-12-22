import ImportedProofs.Secp256k1Sign.DatagramArgumentsX86_64
import ImportedProofs.Secp256k1Sign.DatagramLastTraceX86_64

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

/-- Caller buffers, linked images, and platform grants at reachable call sites. -/
structure Ticket (A : Authority) (l : LinkLayout) (d : PacketDecode.X86_64.Program) (b : Buffers) (i : Input) (f g : Grants) (s : X86.Cpu) where
  start : Start l b i f s
  next : NextCopy l g s
  off : HeaderSpace b s
  state : (byteView s.mem).read64 (b.scratch+8) = b.state
  hit : canonical (target l s.rip .packetDecode) = true
  link : d.wrapper = target l s.rip .packetDecode
  decoder : Authority
  load : ∀ t u xs ys, CopiedPacket l b i f g s t u xs ys →
    PacketDecode.X86_64.DatagramLoader d decoder (toDecoder l u) i.inbound
  tick : Nat
  schedule : ∀ u (a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)), a.entry.call.Environment
  route : ∀ t u xs ys, CopiedPacket l b i f g s t u xs ys →
    ∀ a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u), a.entry.authority = decoder →
      RouteAccess A s t u a (schedule u a) tick

variable {q : Ticket A l d b i f g s}

structure Arrival (q : Ticket A l d b i f g s) (t u : X86.Cpu)
    (xs ys : List Observation) where
  copies : CopiedPacket l b i f g s t u xs ys
  landing : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)
  authority : landing.entry.authority = q.decoder
  rights : RouteAccess A s t u landing (q.schedule u landing) q.tick

theorem Ticket.arrival (q : Ticket A l d b i f g s) (copies : CopiedPacket l b i f g s t u xs ys) :
    Nonempty (Arrival q t u xs ys) := by
  have entry := copies.decoder q.off q.state q.hit q.link (q.load _ _ _ _ copies)
  obtain ⟨landing,auth⟩ := copies.land q.off q.state q.hit d q.link q.decoder entry
  exact ⟨⟨copies,landing,auth,q.route _ _ _ _ copies _ auth⟩⟩

structure Journey (q : Ticket A l d b i f g s) where
  t : X86.Cpu
  u : X86.Cpu
  xs : List Observation
  ys : List Observation
  front : Arrival q t u xs ys
  events : List NativeEvent
  v : X86.Cpu
  decode : Routed front.landing (q.schedule u front.landing) q.tick events v
  child : Option ChildTrace
  final : X86.Cpu
  done : Completion A l s t u v b i child final

theorem Ticket.complete (q : Ticket A l d b i f g s) :
    ∃ z : Journey q, let xs := z.xs; let ys := z.ys; xs.length = 36 ∧ ys.length = i.packet.size + 4 := by
  obtain ⟨t,u,_,_,xs,ys,copy,_,first,second⟩ :=
    q.start.pair q.start rfl rfl rfl q.next q.next
  obtain ⟨a⟩ := q.arrival copy
  obtain ⟨events,v,tr,final,path,done⟩ := a.rights.complete copy
  exact ⟨⟨t,u,xs,ys,a,events,v,path,tr,final,done⟩,first,second⟩

end Discv5.OnDatagram.X86_64
