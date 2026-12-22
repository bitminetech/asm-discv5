import ImportedProofs.Secp256k1Sign.StepHandlerPairX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {s' t' u v : Cpu} {Q : Word → Prop} {root actions root' work' actions' sp' : Word}

def EventPublic (P Q : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (left right : OnDatagram.Buffers)
    (t t' : Cpu) (cmd : Option Command) (size n : Nat) :=
  ∀ c, cmd = some c → ∀ a d,
    ReachedPoint left t a → ReachedPoint right t' d →
    Available P l A base a c size n → Available Q l A base d c size n →
    HandlerPublic P Q l A base a d c n

inductive EventPair (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (left right : OnDatagram.Buffers)
    (t t' : Cpu) : Option Command → Cpu → Cpu → Prop where
  | skip : EventPair l A base left right t t' none t t'
  | call {a d c y z}
      (first : ReachedPoint left t a) (second : ReachedPoint right t' d)
      (same : HandlerPair l A base a d c y z) :
      EventPair l A base left right t t' (some c) (loopHead base y) (loopHead base z)

def EventProgress (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base sp root work actions : Word)
    (s t : Cpu) (node : NodeId) (b : Stream) (p n : Nat) (e : Event) (es : List Event) (u : Cpu) :=
  EventReturn l A base (buffers root work actions s) t (dispatch node b e) u ∧
      Stable P s u ∧ limit u = limit s ∧ LoopAt l A base sp work u b (p+e.size) (n-e.size) es

theorem Selected.point (h : Selected l A base sp work s t node b p n e es)
    (g : EventAccess P l A base root work actions s t node b e n)
    {c : Command} (chosen : dispatch node b e = some c) :
    ∃ a, ReachedPoint (buffers root work actions s) t a ∧ Available P l A base a c e.size (n-e.size) ∧
      ∀ out, Responded P l A base a c (n-e.size) out →
        EventProgress P l A base sp root work actions s t node b p n e es (loopHead base out) := by
  have saved : Stable P s t := by
    intro q hq
    rw [h.path.memory]
    exact Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (g.saved q hq)
  obtain ⟨pc,entry⟩ := h.enter (actions := actions) chosen g.apart (g.identity c chosen)
  obtain ⟨a,hit,ready,finish⟩ :=
    (g.access c chosen).point g.text pc h.code h.live entry
  refine ⟨a,hit,ready,?_⟩
  intro out answer
  obtain ⟨run,frame,installed⟩ := finish out answer
  obtain ⟨back,loop⟩ := h.resume frame installed g.target g.sep
  unfold EventProgress
  rw [chosen]
  exact ⟨.call run back,saved.trans (fun q hq => frame.kept q hq),frame.stop.trans h.path.stop,loop⟩

theorem Selected.ignored (h : Selected l A base sp work s t node b p n e es)
    (g : EventAccess P l A base root work actions s t node b e n)
    (chosen : dispatch node b e = none) :
    EventProgress P l A base sp root work actions s t node b p n e es t := by
  have saved : Stable P s t := by
    intro q hq
    rw [h.path.memory]
    exact Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (g.saved q hq)
  unfold EventProgress
  rw [chosen]
  exact ⟨.skip,saved,h.path.stop,h.skip chosen⟩

theorem Selected.pair (h : Selected l A base sp work s t node b p n e es)
    (g : EventAccess P l A base root work actions s t node b e n)
    (k : Selected l A base sp' work' s' t' node b p n e es)
    (f : EventAccess Q l A base root' work' actions' s' t' node b e n)
    (pub : EventPublic P Q l A base (buffers root work actions s) (buffers root' work' actions' s')
      t t' (dispatch node b e) e.size (n-e.size)) :
    ∃ u v, EventProgress P l A base sp root work actions s t node b p n e es u ∧
      EventProgress Q l A base sp' root' work' actions' s' t' node b p n e es v ∧
      EventPair l A base (buffers root work actions s) (buffers root' work' actions' s') t t' (dispatch node b e) u v := by
  cases chosen : dispatch node b e with
  | none => exact ⟨_,_,h.ignored g chosen,k.ignored f chosen,.skip⟩
  | some c =>
    obtain ⟨a,first,one,resume⟩ := h.point g chosen
    obtain ⟨d,second,two,back⟩ := k.point f chosen
    obtain ⟨y,z,x,w,both⟩ := (pub c chosen a d first second one two).pair one two
    exact ⟨_,_,resume y x,back z w,.call first second both⟩

end Discv5.Step.X86_64
