import ImportedProofs.Secp256k1Sign.StepEventRunRISCV64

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

variable {root actions : Word} {initial : CPU} {total : Nat} {items : List Event}

structure Crossing (l : LinkLayout) (base root work actions : Word)
    (s : CPU) (cmd : Option Command) (t : CPU) : Prop where
  test : Polled l base s (poll s)
  route : Dispatched l base (poll s) (issueEvent (poll s))
  result : EventReturn l base (buffers root work actions (poll s))
    (issueEvent (poll s)) cmd t

/-- Only prefixes of the validated stream can request another event loan. -/
inductive Prefix (l : LinkLayout) (base root work actions : Word)
    (node : NodeId) (b : Stream) (initial : CPU) (total : Nat) (items : List Event) :
    CPU → Nat → Nat → List Event → Prop where
  | start : Prefix l base root work actions node b initial total items initial 0 total items
  | more {s p n e es t}
      (earlier : Prefix l base root work actions node b initial total items s p n (e :: es))
      (one : Crossing l base root work actions s (dispatch node b e) t) :
      Prefix l base root work actions node b initial total items t (p+e.size) (n-e.size) es

structure StreamAccess (P : Word → Prop) (l : LinkLayout) (base root work actions : Word)
    (node : NodeId) (b : Stream) (initial : CPU) (total : Nat) (items : List Event) : Prop where
  test : ∀ {s p n es}, Prefix l base root work actions node b initial total items s p n es →
    Ready (loopCode.map ordinary) s
  next : ∀ {s p n e es}, Prefix l base root work actions node b initial total items s p n (e :: es) →
    ItemAccess (poll s) ∧
      EventAccess P l base root work actions (poll s) (issueEvent (poll s)) node b e n

inductive Drained (l : LinkLayout) (base root work actions : Word) :
    CPU → List (Option Command) → CPU → Prop where
  | stop {s} (test : Polled l base s (poll s)) : Drained l base root work actions s [] (poll s)
  | more {s t u cmd rest} (one : Crossing l base root work actions s cmd t)
      (later : Drained l base root work actions t rest u) :
      Drained l base root work actions s (cmd :: rest) u

theorem StreamAccess.drain (g : StreamAccess P l base root work actions node b initial total items)
    (prior : Prefix l base root work actions node b initial total items s p n es)
    (h : LoopAt l base sp work s b p n es) :
    ∃ t, Drained l base root work actions s (es.map (dispatch node b)) t ∧
      Stable P s t ∧ ∃ k r, AfterPoll l base sp work t b k r [] := by
  induction es generalizing s p n with
  | nil =>
    obtain ⟨ran,last⟩ := h.test (g.test prior)
    have mem : (poll s).mem = s.mem := (loop_effect s base h.pc).2.memory
    exact ⟨_,.stop ran,fun q _ => by rw [mem],p,n,last⟩
  | cons e es ih =>
    obtain ⟨ran,after⟩ := h.test (g.test prior)
    have mem : (poll s).mem = s.mem := (loop_effect s base h.pc).2.memory
    have kept : Stable P s (poll s) := fun q _ => by rw [mem]
    obtain ⟨access,grant⟩ := g.next prior
    obtain ⟨route,choice⟩ := after.select access node
    obtain ⟨t,child,frame,loop⟩ := choice.process grant
    have one : Crossing l base root work actions s (dispatch node b e) t := ⟨ran,route,child⟩
    obtain ⟨u,path,save,finish⟩ := ih (.more prior one) loop
    exact ⟨u,.more one path,kept.trans (frame.trans save),finish⟩

end Discv5.Step.RISCV64
