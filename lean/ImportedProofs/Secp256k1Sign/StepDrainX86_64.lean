import ImportedProofs.Secp256k1Sign.StepEventRunX86_64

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

variable {root actions : Word} {initial : Cpu} {total : Nat} {items : List Event}

structure Crossing (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root work actions : Word)
    (s : Cpu) (cmd : Option Command) (t : Cpu) : Prop where
  test : Polled l A base s (poll s)
  route : Dispatched l A base (poll s) (issueEvent (poll s))
  result : EventReturn l A base (buffers root work actions (poll s))
    (issueEvent (poll s)) cmd t

/-- Only prefixes of the validated stream can request another event loan. -/
inductive Prefix (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root work actions : Word)
    (node : NodeId) (b : Stream) (initial : Cpu) (total : Nat) (items : List Event) :
    Cpu → Nat → Nat → List Event → Prop where
  | start : Prefix l A base root work actions node b initial total items initial 0 total items
  | more {s p n e es t}
      (earlier : Prefix l A base root work actions node b initial total items s p n (e :: es))
      (one : Crossing l A base root work actions s (dispatch node b e) t) :
      Prefix l A base root work actions node b initial total items t (p+e.size) (n-e.size) es

structure StreamAccess (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root work actions : Word)
    (node : NodeId) (b : Stream) (initial : Cpu) (total : Nat) (items : List Event) : Prop where
  test : ∀ {s p n es}, Prefix l A base root work actions node b initial total items s p n es →
    PollAccess A base s
  next : ∀ {s p n e es}, Prefix l A base root work actions node b initial total items s p n (e :: es) →
    ItemAccess A base (poll s) n ∧
      EventAccess P l A base root work actions (poll s) (issueEvent (poll s)) node b e n

inductive Drained (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root work actions : Word) :
    Cpu → List (Option Command) → Cpu → Prop where
  | stop {s} (test : Polled l A base s (poll s)) : Drained l A base root work actions s [] (poll s)
  | more {s t u cmd rest} (one : Crossing l A base root work actions s cmd t)
      (later : Drained l A base root work actions t rest u) :
      Drained l A base root work actions s (cmd :: rest) u

/-- Retain the actual cursors and decoded choices at every iteration.
    The final poll must observe the end of the validated stream. -/
inductive Tour (l : LinkLayout) (A : Crypto.Baseline.Authority) (base sp root work actions : Word)
    (node : NodeId) (b : Stream) : Cpu → Nat → Nat → List Event → Cpu → Prop where
  | stop {s p n} (before : LoopAt l A base sp work s b p n [])
      (test : Polled l A base s (poll s))
      (fixed : limit (poll s) = limit s)
      (last : AfterPoll l A base sp work (poll s) b p n []) :
      Tour l A base sp root work actions node b s p n [] (poll s)
  | more {s p n t u e es}
      (before : LoopAt l A base sp work s b p n (e :: es))
      (after : AfterPoll l A base sp work (poll s) b p n (e :: es))
      (fixed : limit (poll s) = limit s) (returned : limit t = limit (poll s))
      (choice : Selected l A base sp work (poll s) (issueEvent (poll s)) node b p n e es)
      (one : Crossing l A base root work actions s (dispatch node b e) t)
      (later : Tour l A base sp root work actions node b t (p+e.size) (n-e.size) es u) :
      Tour l A base sp root work actions node b s p n (e :: es) u

theorem StreamAccess.drain (g : StreamAccess P l A base root work actions node b initial total items)
    (prior : Prefix l A base root work actions node b initial total items s p n es)
    (h : LoopAt l A base sp work s b p n es) :
    ∃ t, Drained l A base root work actions s (es.map (dispatch node b)) t ∧
      Tour l A base sp root work actions node b s p n es t ∧
      Stable P s t ∧ ∃ k r, AfterPoll l A base sp work t b k r [] := by
  induction es generalizing s p n with
  | nil =>
    obtain ⟨ran,last⟩ := h.test (g.test prior)
    have fixed : limit (poll s) = limit s := by
      obtain ⟨_,_,mem,_,regs⟩ := loop_effect s base h.pc h.live (g.test prior).target
      rw [limit,limit,poll,mem,regs]
    have mem : (poll s).mem = s.mem := (loop_effect s base h.pc h.live (g.test prior).target).2.2.1
    exact ⟨_,.stop ran,.stop h ran fixed last,fun q _ => by rw [mem],p,n,last⟩
  | cons e es ih =>
    obtain ⟨ran,after⟩ := h.test (g.test prior)
    have fixed : limit (poll s) = limit s := by
      obtain ⟨_,_,mem,_,regs⟩ := loop_effect s base h.pc h.live (g.test prior).target
      rw [limit,limit,poll,mem,regs]
    have mem : (poll s).mem = s.mem := (loop_effect s base h.pc h.live (g.test prior).target).2.2.1
    have kept : Stable P s (poll s) := fun q _ => by rw [mem]
    obtain ⟨access,grant⟩ := g.next prior
    obtain ⟨route,choice⟩ := after.select access node
    obtain ⟨t,child,frame,returned,loop⟩ := choice.process grant
    have one : Crossing l A base root work actions s (dispatch node b e) t := ⟨ran,route,child⟩
    obtain ⟨u,path,tour,save,finish⟩ := ih (.more prior one) loop
    exact ⟨u,.more one path,.more h after fixed returned choice one tour,kept.trans (frame.trans save),finish⟩

end Discv5.Step.X86_64
