import ImportedProofs.Secp256k1Sign.DatagramFrontTraceARM64
import ImportedProofs.Secp256k1Sign.DatagramTicketARM64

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

section
variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i j : Input} {s t : State}
  {g : Decoder}

theorem Continuation.together {base' sp' : Word} {l' : LinkLayout} {a : Landing g l base sp b i s}
    {c : Landing g l' base' sp' b j t}
    {env other tick start} (h : Continuation a env tick) (k : Continuation c other start)
    (same : SamePacket i j) (link : l = l') (ip : base = base') (stack : sp = sp') :
    ∃ x y events, Routed a env tick events x ∧ Routed c other start events y ∧
      routeEvents l x = routeEvents l' y := by
  subst l' base' sp'
  exact h.same_packet k same

end

structure Through (q : Ticket l d b i s) where
  t : Arm64.State
  u : Arm64.State
  xs : List Copy.ARM64.Observation
  ys : List Copy.ARM64.Observation
  front : Arrival q t u xs ys
  events : List InstructionObservation
  v : Arm64.State
  decode : Routed front.landing (q.schedule u front.landing) q.tick events v

variable {j : Input} {s' : Arm64.State}
  {q : Ticket l d b i s} {w : Ticket l d b j s'}


structure Aligned (a : Through q) (c : Through w) : Prop where
  endpoint : a.xs = c.xs
  packet : a.ys = c.ys
  bounded : a.xs.length ≤ 164 ∧ a.ys.length ≤ 5 * i.packet.size + 4
  front : frontEvents l s a.t a.u = frontEvents l s' c.t c.u
  decode : a.events = c.events
  route : routeEvents l a.v = routeEvents l c.v
  last : lastEvents l i a.v = lastEvents l j c.v

theorem Ticket.together (q : Ticket l d b i s) (w : Ticket l d b j s')
    (same : SamePacket i j) (pc : s.pc = s'.pc) (sp : s.sp = s'.sp)
    (back : s.readReg64 .lr = s'.readReg64 .lr) :
    ∃ a : Through q, ∃ c : Through w, Aligned a c := by
  obtain ⟨t,u,t',u',xs,ys,copy,copy',len,count⟩ :=
    q.start.pair w.start pc.symm sp.symm same.public.size.symm q.next w.next
  obtain ⟨a⟩ := q.arrival copy
  obtain ⟨c⟩ := w.arrival copy'
  obtain ⟨v,v',events,path,path',route⟩ := a.rights.next.together c.rights.next same rfl pc
    (by rw [sp])
  have left := copy.fields a.rights.live a.rights.read
  have right := copy'.fields c.rights.live c.rights.read
  rw [← pc,← sp] at right
  have last := last_public path.selected path'.selected
    (a.rights.exit_read copy path) (c.rights.exit_read copy' path')
    same.public pc sp back
  exact ⟨⟨t,u,xs,ys,a,events,v,path⟩,⟨t',u',xs,ys,c,events,v',path'⟩,
    rfl,rfl,⟨len,count⟩,left.public right l same.ipv4,rfl,route,last⟩

end Discv5.OnDatagram.ARM64
