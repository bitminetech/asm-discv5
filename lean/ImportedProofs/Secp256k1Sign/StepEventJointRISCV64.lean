import ImportedProofs.Secp256k1Sign.StepHandlerPairRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {s' t' u v : CPU} {Q : Word → Prop} {root actions root' work' actions' sp' : Word}

def EventPublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (left right : OnDatagram.Buffers)
    (t t' : CPU) (cmd : Option Command) (size n : Nat) :=
  ∀ c, cmd = some c → ∀ a d,
    ReachedPoint l base left t c a → ReachedPoint l base right t' c d →
    Available P l base a c size n → Available Q l base d c size n →
    HandlerPublic P Q l base a d c n

inductive EventPair (l : LinkLayout) (base : Word) (left right : OnDatagram.Buffers)
    (t t' : CPU) : Option Command → CPU → CPU → Prop where
  | skip : EventPair l base left right t t' none t t'
  | call {a d c y z}
      (first : ReachedPoint l base left t c a) (second : ReachedPoint l base right t' c d)
      (same : HandlerPair l base a d c y z) :
      EventPair l base left right t t' (some c) (loopHead base y) (loopHead base z)

def EventProgress (P : Word → Prop) (l : LinkLayout) (base sp root work actions : Word)
    (s t : CPU) (node : NodeId) (b : Stream) (p n : Nat) (e : Event) (es : List Event) (u : CPU) :=
  EventReturn l base (buffers root work actions s) t (dispatch node b e) u ∧
      Stable P s u ∧ u.reg 23 = s.reg 23 ∧ LoopAt l base sp work u b (p+e.size) (n-e.size) es

theorem Selected.point (h : Selected l base sp work s t node b p n e es)
    (g : EventAccess P l base root work actions s t node b e n)
    {c : Command} (chosen : dispatch node b e = some c) :
    ∃ a, ReachedPoint l base (buffers root work actions s) t c a ∧ Available P l base a c e.size (n-e.size) ∧
      ∀ out, Responded P l base a c (n-e.size) out →
        EventProgress P l base sp root work actions s t node b p n e es (loopHead base out) := by
  have saved : Stable P s t := by
    intro q hq
    rw [h.path.memory]
  obtain ⟨pc,entry⟩ := h.enter (actions := actions) chosen (g.identity c chosen)
  obtain ⟨a,hit,ready,finish⟩ :=
    (g.access c chosen).point g.text pc h.code entry
  refine ⟨a,hit,ready,?_⟩
  intro out answer
  obtain ⟨run,frame,installed⟩ := finish out answer
  obtain ⟨back,loop⟩ := h.resume frame installed
  unfold EventProgress
  rw [chosen]
  exact ⟨.call run back,saved.trans (fun q hq => frame.kept q hq),frame.stop.trans h.path.stop,loop⟩

theorem Selected.ignored (h : Selected l base sp work s t node b p n e es)
    (_g : EventAccess P l base root work actions s t node b e n)
    (chosen : dispatch node b e = none) :
    EventProgress P l base sp root work actions s t node b p n e es t := by
  have saved : Stable P s t := by
    intro q hq
    rw [h.path.memory]
  unfold EventProgress
  rw [chosen]
  exact ⟨.skip,saved,h.path.stop,h.skip chosen⟩

theorem Selected.pair (h : Selected l base sp work s t node b p n e es)
    (g : EventAccess P l base root work actions s t node b e n)
    (k : Selected l base sp' work' s' t' node b p n e es)
    (f : EventAccess Q l base root' work' actions' s' t' node b e n)
    (pub : EventPublic P Q l base (buffers root work actions s) (buffers root' work' actions' s')
      t t' (dispatch node b e) e.size (n-e.size)) :
    ∃ u v, EventProgress P l base sp root work actions s t node b p n e es u ∧
      EventProgress Q l base sp' root' work' actions' s' t' node b p n e es v ∧
      EventPair l base (buffers root work actions s) (buffers root' work' actions' s') t t' (dispatch node b e) u v := by
  cases chosen : dispatch node b e with
  | none => exact ⟨_,_,h.ignored g chosen,k.ignored f chosen,.skip⟩
  | some c =>
    obtain ⟨a,first,one,resume⟩ := h.point g chosen
    obtain ⟨d,second,two,back⟩ := k.point f chosen
    obtain ⟨y,z,x,w,both⟩ := (pub c chosen a d first second one two).pair one two
    exact ⟨_,_,resume y x,back z w,.call first second both⟩

end Discv5.Step.RISCV64
