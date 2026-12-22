import ImportedProofs.Secp256k1Sign.StepPacketRunX86_64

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

variable {j : Input} {B : Authority} {f' g' : Grants} {s' : X86.Cpu}
  {q : Ticket A l d b i f g s} {w : Ticket B l d b j f' g' s'}

/-- Public inputs and the child deployment obligations, restricted to
    handler calls reached by the two executions. -/
structure LoopPublic (q : Ticket A l d b i f g s) (w : Ticket B l d b j f' g' s') (W V : BitVec 64 → Prop) : Prop where
  packet : SamePacket i j
  pc : s.rip = s'.rip
  sp : s.regs.rsp = s'.regs.rsp
  handlers : ∀ (a : Through q) (c : Through w) (d₁ d₂ : Delivery),
    Arrived A l s a.t a.u a.v b i d₁ →
    Arrived B l s' c.t c.u c.v b j d₂ →
    ∃ (h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)))
      (h' : Service b j d₂ (dispatchTo l d₂.destination (decideRoute l c.v))),
      ServiceAccess A l s h ∧
      ServiceAccess B l s' h' ∧
      h.stepLoan W ∧ h'.stepLoan V ∧
      PublicTasks h.task h'.task

variable {W V : BitVec 64 → Prop}

theorem LoopPublic.couple (pub : LoopPublic q w W V)
    (h₁ : StepLoan q W) (h₂ : StepLoan w V) (a : Through q) (c : Through w) :
    ∃ es fs y z, Coupled a c es fs y z ∧
      (∀ p, W p → y.mem.read p = s.mem.read p) ∧
      (∀ p, V p → z.mem.read p = s'.mem.read p) := by
  have flags := pub.packet.public.flag
  cases left : reference i with
  | none =>
    have right : reference j = none := by
      cases eq : reference j with
      | none => rfl
      | some d₂ => rw [left,eq] at flags; contradiction
    have h := a.front.rights.discard a.front.copies a.decode left
    have h' := c.front.rights.discard c.front.copies c.decode right
    refine ⟨_,_,_,_,.drop h h',?_,?_⟩
    · rw [h.memory]; exact h₁.decoded a
    · rw [h'.memory]; exact h₂.decoded c
  | some d₁ =>
    cases right : reference j with
    | none => rw [left,right] at flags; contradiction
    | some d₂ =>
      have lhs := a.front.rights.arrive a.front.copies a.decode left
      have rhs := c.front.rights.arrive c.front.copies c.decode right
      obtain ⟨h,h',grant,grant',free,free',same⟩ := pub.handlers a c d₁ d₂ lhs rhs
      have one : Station A l s h := ⟨lhs.site,lhs.frame,grant⟩
      have two : Station B l s' h' := ⟨rhs.site,rhs.frame,grant'⟩
      obtain ⟨_,_,_,_,run,run',pair,eq,tail⟩ := one.pair two same pub.pc pub.sp
      refine ⟨_,_,_,_,.handle lhs rhs h h' one two run run' pair eq tail,?_,?_⟩
      · intro p hp
        rw [run.memory,run.report.step_frame free p hp]
        obtain ⟨_,_,_,_,_,mem,_,_⟩ := a.decode.selected.called left (a.front.rights.next.hit _)
        rw [mem,BitVec.add_sub_cancel,store64_outside _ _ _ _ (h₁.push p hp)]
        have body := a.decode.selected.mem
        rw [afterStatus,left] at body
        rw [← byte_reader,body,reset_outside _ _ _ (h₁.reset p hp),byte_reader]
        exact h₁.decoded a p hp
      · intro p hp
        rw [run'.memory,run'.report.step_frame free' p hp]
        obtain ⟨_,_,_,_,_,mem,_,_⟩ := c.decode.selected.called right (c.front.rights.next.hit _)
        rw [mem,BitVec.add_sub_cancel,store64_outside _ _ _ _ (h₂.push p hp)]
        have body := c.decode.selected.mem
        rw [afterStatus,right] at body
        rw [← byte_reader,body,reset_outside _ _ _ (h₂.reset p hp),byte_reader]
        exact h₂.decoded c p hp

theorem Ticket.loop_pair (q : Ticket A l d b i f g s) (w : Ticket B l d b j f' g' s') (pub : LoopPublic q w W V)
    (h₁ : StepLoan q W) (h₂ : StepLoan w V) :
    ∃ a : Journey q, ∃ c : Journey w, Twin a c ∧
      (∀ p, W p → a.final.mem.read p = s.mem.read p) ∧
      (∀ p, V p → c.final.mem.read p = s'.mem.read p) := by
  obtain ⟨a,c,matched⟩ := q.together w pub.packet pub.pc pub.sp
  obtain ⟨es,fs,y,z,pair,one,two⟩ := pub.couple h₁ h₂ a c
  obtain ⟨left,right⟩ := pair.runs
  exact ⟨⟨a.t,a.u,a.xs,a.ys,a.front,a.events,a.v,a.decode,es,y,left⟩,
    ⟨c.t,c.u,c.xs,c.ys,c.front,c.events,c.v,c.decode,fs,z,right⟩,⟨matched,pair⟩,one,two⟩

end Discv5.OnDatagram.X86_64
