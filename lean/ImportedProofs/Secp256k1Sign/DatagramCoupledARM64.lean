import ImportedProofs.Secp256k1Sign.DatagramThroughARM64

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

variable {j : Input} {s' : Arm64.State}
  {q : Ticket l d b i s} {w : Ticket l d b j s'}

/-- Public inputs and the child deployment obligations, restricted to
    handler calls reached by the two executions. -/
structure Comparable (q : Ticket l d b i s) (w : Ticket l d b j s') : Prop where
  packet : SamePacket i j
  pc : s.pc = s'.pc
  sp : s.sp = s'.sp
  back : s.readReg64 .lr = s'.readReg64 .lr
  handlers : ∀ (a : Through q) (c : Through w) (d₁ d₂ : Delivery),
    Arrived l s a.t a.u a.v b i d₁ →
    Arrived l s' c.t c.u c.v b j d₂ →
    ∃ (h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)))
      (h' : Service b j d₂ (dispatchTo l d₂.destination (decideRoute l c.v))),
      ServiceAccess l s h ∧
      ServiceAccess l s' h' ∧
      PublicTasks h.task h'.task

inductive Coupled (a : Through q) (c : Through w) :
    Option ChildTrace → Option ChildTrace → Arm64.State → Arm64.State → Prop where
  | drop (left : Discarded l s a.t a.u a.v i)
      (right : Discarded l s' c.t c.u c.v j) :
      Coupled a c none none (runDecoded (block l .exit) (decideRoute l a.v)) (runDecoded (block l .exit) (decideRoute l c.v))
  | handle {d₁ d₂ : Delivery} {es fs y z}
      (left : Arrived l s a.t a.u a.v b i d₁)
      (right : Arrived l s' c.t c.u c.v b j d₂)
      (h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)))
      (h' : Service b j d₂ (dispatchTo l d₂.destination (decideRoute l c.v)))
      (one : Station l s h)
      (two : Station l s' h')
      (run : CompletedService l s h es y)
      (run' : CompletedService l s' h' fs z)
      (pair : ChildPair h.task h'.task es fs y z)
      (same : d₁.destination = d₂.destination)
      (tail : tailEvents l d₁.destination y = tailEvents l d₂.destination z) :
      Coupled a c (some es) (some fs)
        (finishAt l d₁.destination y)
        (finishAt l d₂.destination z)

variable {a : Through q} {c : Through w}

theorem Coupled.runs {es fs y z}
    (pair : Coupled a c es fs y z) :
    Completion l s a.t a.u a.v b i es y ∧
    Completion l s' c.t c.u c.v b j fs z := by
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
      have one : Station l s h := ⟨lhs.site,lhs.frame,grant⟩
      have two : Station l s' h' := ⟨rhs.site,rhs.frame,grant'⟩
      obtain ⟨_,_,_,_,run,run',pair,eq,tail⟩ := one.pair two same pub.pc pub.sp pub.back
      exact ⟨_,_,_,_,.handle lhs rhs h h' one two run run' pair eq tail⟩

end Discv5.OnDatagram.ARM64
