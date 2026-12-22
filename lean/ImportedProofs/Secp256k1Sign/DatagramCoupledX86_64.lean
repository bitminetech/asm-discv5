import ImportedProofs.Secp256k1Sign.DatagramThroughX86_64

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
structure Comparable (q : Ticket A l d b i f g s) (w : Ticket B l d b j f' g' s') : Prop where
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
      PublicTasks h.task h'.task

inductive Coupled (a : Through q) (c : Through w) :
    Option ChildTrace → Option ChildTrace → X86.Cpu → X86.Cpu → Prop where
  | drop (left : Discarded A l s a.t a.u a.v i)
      (right : Discarded B l s' c.t c.u c.v j) :
      Coupled a c none none (execute (block l .exit) (decideRoute l a.v)) (execute (block l .exit) (decideRoute l c.v))
  | handle {d₁ d₂ : Delivery} {es fs y z}
      (left : Arrived A l s a.t a.u a.v b i d₁)
      (right : Arrived B l s' c.t c.u c.v b j d₂)
      (h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)))
      (h' : Service b j d₂ (dispatchTo l d₂.destination (decideRoute l c.v)))
      (one : Station A l s h)
      (two : Station B l s' h')
      (run : CompletedService A l s h es y)
      (run' : CompletedService B l s' h' fs z)
      (pair : ChildPair h.task h'.task es fs y z)
      (same : d₁.destination = d₂.destination)
      (tail : tailEvents l d₁.destination y = tailEvents l d₂.destination z) :
      Coupled a c (some es) (some fs)
        (finishAt l d₁.destination y)
        (finishAt l d₂.destination z)

variable {a : Through q} {c : Through w}

theorem Coupled.runs {es fs y z}
    (pair : Coupled a c es fs y z) :
    Completion A l s a.t a.u a.v b i es y ∧
    Completion B l s' c.t c.u c.v b j fs z := by
  cases pair with
  | drop left right => exact ⟨.drop left,.drop right⟩
  | handle left right h h' one two run run' _ _ _ =>
    exact ⟨.handle left h one run,.handle right h' two run'⟩

theorem Comparable.couple (pub : Comparable q w) (a : Through q) (c : Through w) :
    ∃ es fs y z, Coupled a c es fs y z := by
  have flags := pub.packet.public.flag
  cases left : reference i with
  | none =>
    have right : reference j = none := by
      cases eq : reference j with
      | none => rfl
      | some d₂ => rw [left,eq] at flags; contradiction
    exact ⟨_,_,_,_,.drop (a.front.rights.discard a.front.copies a.decode left)
      (c.front.rights.discard c.front.copies c.decode right)⟩
  | some d₁ =>
    cases right : reference j with
    | none => rw [left,right] at flags; contradiction
    | some d₂ =>
      have lhs := a.front.rights.arrive a.front.copies a.decode left
      have rhs := c.front.rights.arrive c.front.copies c.decode right
      obtain ⟨h,h',grant,grant',same⟩ := pub.handlers a c d₁ d₂ lhs rhs
      have one : Station A l s h := ⟨lhs.site,lhs.frame,grant⟩
      have two : Station B l s' h' := ⟨rhs.site,rhs.frame,grant'⟩
      obtain ⟨_,_,_,_,run,run',pair,eq,tail⟩ := one.pair two same pub.pc pub.sp
      exact ⟨_,_,_,_,.handle lhs rhs h h' one two run run' pair eq tail⟩

end Discv5.OnDatagram.X86_64
