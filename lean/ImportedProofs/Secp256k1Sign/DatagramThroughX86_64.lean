import ImportedProofs.Secp256k1Sign.DatagramFrontTraceX86_64
import ImportedProofs.Secp256k1Sign.DatagramTicketX86_64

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

section
variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i j : Input} {s t : Cpu}
  {g : PacketDecode.X86_64.Program}

theorem Continuation.together {base' sp' : Word} {l' : LinkLayout} {a : Landing g l base sp b i s}
    {c : Landing g l' base' sp' b j t}
    {env other tick start} (h : Continuation a env tick) (k : Continuation c other start)
    (same : SamePacket i j) (link : l = l') (ip : base = base') (stack : sp = sp') :
    ∃ x y events, Routed a env tick events x ∧ Routed c other start events y ∧
      routeEvents l x = routeEvents l' y := by
  subst l' base' sp'
  exact h.same_packet k same

end

structure Through (q : Ticket A l d b i f g s) where
  t : X86.Cpu
  u : X86.Cpu
  xs : List Observation
  ys : List Observation
  front : Arrival q t u xs ys
  events : List NativeEvent
  v : X86.Cpu
  decode : Routed front.landing (q.schedule u front.landing) q.tick events v

variable {j : Input} {B : Authority} {f' g' : Grants} {s' : X86.Cpu}
  {q : Ticket A l d b i f g s} {w : Ticket B l d b j f' g' s'}


structure Aligned (a : Through q) (c : Through w) : Prop where
  endpoint : a.xs = c.xs
  packet : a.ys = c.ys
  bounded : a.xs.length = 36 ∧ a.ys.length = i.packet.size + 4
  front : frontEvents l s a.t a.u = frontEvents l s' c.t c.u
  decode : a.events = c.events
  route : routeEvents l a.v = routeEvents l c.v
  last : lastEvents l i a.v = lastEvents l j c.v

theorem Ticket.together (q : Ticket A l d b i f g s) (w : Ticket B l d b j f' g' s')
    (same : SamePacket i j) (pc : s.rip = s'.rip) (sp : s.regs.rsp = s'.regs.rsp) :
    ∃ a : Through q, ∃ c : Through w, Aligned a c := by
  obtain ⟨t,u,t',u',xs,ys,copy,copy',len,count⟩ :=
    q.start.pair w.start pc.symm sp.symm same.public.size.symm q.next w.next
  obtain ⟨a⟩ := q.arrival copy
  obtain ⟨c⟩ := w.arrival copy'
  obtain ⟨v,v',events,path,path',route⟩ := a.rights.next.together c.rights.next same rfl pc
    (by rw [sp])
  have left := copy.fields
  have right := copy'.fields
  rw [← pc,← sp] at right
  have last := last_public path.selected path'.selected
    same.public pc sp
  exact ⟨⟨t,u,xs,ys,a,events,v,path⟩,⟨t',u',xs,ys,c,events,v',path'⟩,
    rfl,rfl,⟨len,count⟩,left.public right l same.ipv4,rfl,route,last⟩

end Discv5.OnDatagram.X86_64
