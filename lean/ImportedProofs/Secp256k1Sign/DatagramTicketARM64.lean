import ImportedProofs.Secp256k1Sign.DatagramArgumentsARM64
import ImportedProofs.Secp256k1Sign.DatagramLastTraceARM64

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

/-- Caller buffers, linked images, and platform grants at reachable call sites. -/
structure Ticket (l : LinkLayout) (d : Decoder) (b : Buffers) (i : Input) (s : Arm64.State) where
  start : Start l b i s
  next : NextCopy l i s
  off : ∀ j < 32, 96 ≤ (b.scratch + BitVec.ofNat 64 j - (s.sp-96)).toNat
  state : s.mem.read64 (b.scratch+8) = b.state
  access : ∀ t u xs ys, CopiedPacket l b i s t u xs ys → BlockAccess u .decode
  copy : (⟨d.copy,48⟩ : Region).Disjoint (PacketDecode.ARM64.imageRegion (target l s.pc .packetDecode))
  loadBE : (⟨d.loadBE,32⟩ : Region).Disjoint (PacketDecode.ARM64.imageRegion (target l s.pc .packetDecode))
  load : ∀ t u xs ys, CopiedPacket l b i s t u xs ys →
    PacketDecode.ARM64.DatagramLoader (target l s.pc .packetDecode) d.copy d.ctr d.loadBE d.calls
      (toDecoder l u) i.inbound
  tick : Nat
  schedule : ∀ u (a : Landing d l s.pc (s.sp-96) b i (toDecoder l u)), a.entry.call.Environment
  route : ∀ t u xs ys, CopiedPacket l b i s t u xs ys →
    ∀ a : Landing d l s.pc (s.sp-96) b i (toDecoder l u),
      RouteAccess s t u a (schedule u a) tick

variable {q : Ticket l d b i s}

structure Arrival (q : Ticket l d b i s) (t u : Arm64.State)
    (xs ys : List Copy.ARM64.Observation) where
  copies : CopiedPacket l b i s t u xs ys
  landing : Landing d l s.pc (s.sp-96) b i (toDecoder l u)
  rights : RouteAccess s t u landing (q.schedule u landing) q.tick

theorem Ticket.arrival (q : Ticket l d b i s) (copies : CopiedPacket l b i s t u xs ys) :
    Nonempty (Arrival q t u xs ys) := by
  have read := q.access _ _ _ _ copies
  have entry := copies.decoder (d := d) q.off q.state read (q.load _ _ _ _ copies)
  obtain ⟨landing⟩ := copies.land q.off q.state read d entry q.copy q.loadBE
  exact ⟨⟨copies,landing,q.route _ _ _ _ copies landing⟩⟩

structure Journey (q : Ticket l d b i s) where
  t : Arm64.State
  u : Arm64.State
  xs : List Copy.ARM64.Observation
  ys : List Copy.ARM64.Observation
  front : Arrival q t u xs ys
  events : List InstructionObservation
  v : Arm64.State
  decode : Routed front.landing (q.schedule u front.landing) q.tick events v
  child : Option ChildTrace
  final : Arm64.State
  done : Completion l s t u v b i child final

theorem Ticket.complete (q : Ticket l d b i s) :
    ∃ z : Journey q, let xs := z.xs; let ys := z.ys; xs.length ≤ 164 ∧ ys.length ≤ 5 * i.packet.size + 4 := by
  obtain ⟨t,u,_,_,xs,ys,copy,_,first,second⟩ :=
    q.start.pair q.start rfl rfl rfl q.next q.next
  obtain ⟨a⟩ := q.arrival copy
  obtain ⟨events,v,tr,final,path,done⟩ := a.rights.complete copy
  exact ⟨⟨t,u,xs,ys,a,events,v,path,tr,final,done⟩,first,second⟩

end Discv5.OnDatagram.ARM64
