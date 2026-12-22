import ImportedProofs.Secp256k1Sign.StepPacketRunARM64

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
structure LoopPublic (q : Ticket l d b i s) (w : Ticket l d b j s') (W V : BitVec 64 → Prop) : Prop where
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
      h.stepLoan W ∧ h'.stepLoan V ∧
      PublicTasks h.task h'.task

variable {W V : BitVec 64 → Prop}

theorem LoopPublic.couple (pub : LoopPublic q w W V)
    (h₁ : StepLoan q W) (h₂ : StepLoan w V) (a : Through q) (c : Through w) :
    ∃ es fs y z, Coupled a c es fs y z ∧
      (∀ p, W p → y.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, V p → z.mem.read8 p = s'.mem.read8 p) := by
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
      have one : Station l s h := ⟨lhs.site,lhs.frame,grant⟩
      have two : Station l s' h' := ⟨rhs.site,rhs.frame,grant'⟩
      obtain ⟨_,_,_,_,run,run',pair,eq,tail⟩ := one.pair two same pub.pc pub.sp pub.back
      refine ⟨_,_,_,_,.handle lhs rhs h h' one two run run' pair eq tail,?_,?_⟩
      · intro p hp
        rw [run.memory,run.report.step_frame free p hp]
        obtain ⟨_,_,_,_,_,mem,_⟩ := a.decode.selected.called left l
        rw [mem,reset_outside _ _ _ (h₁.reset p hp)]
        exact h₁.decoded a p hp
      · intro p hp
        rw [run'.memory,run'.report.step_frame free' p hp]
        obtain ⟨_,_,_,_,_,mem,_⟩ := c.decode.selected.called right l
        rw [mem,reset_outside _ _ _ (h₂.reset p hp)]
        exact h₂.decoded c p hp

theorem Ticket.loop_pair (q : Ticket l d b i s) (w : Ticket l d b j s') (pub : LoopPublic q w W V)
    (h₁ : StepLoan q W) (h₂ : StepLoan w V) :
    ∃ a : Journey q, ∃ c : Journey w, Twin a c ∧
      (∀ p, W p → a.final.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, V p → c.final.mem.read8 p = s'.mem.read8 p) := by
  obtain ⟨a,c,matched⟩ := q.together w pub.packet pub.pc pub.sp pub.back
  obtain ⟨es,fs,y,z,pair,one,two⟩ := pub.couple h₁ h₂ a c
  obtain ⟨left,right⟩ := pair.runs
  exact ⟨⟨a.t,a.u,a.xs,a.ys,a.front,a.events,a.v,a.decode,es,y,left⟩,
    ⟨c.t,c.u,c.xs,c.ys,c.front,c.events,c.v,c.decode,fs,z,right⟩,⟨matched,pair⟩,one,two⟩

end Discv5.OnDatagram.ARM64
