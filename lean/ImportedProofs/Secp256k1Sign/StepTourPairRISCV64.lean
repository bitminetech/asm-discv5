import ImportedProofs.Secp256k1Sign.StepEventJointRISCV64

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

variable {s' u v initial initial' : CPU} {Q : Word → Prop}
  {root actions root' work' actions' sp' : Word} {total : Nat} {items : List Event}

def StreamPublic (P Q : Word → Prop) (l : LinkLayout)
    (base root work actions root' work' actions' : Word) (node : NodeId) (b : Stream)
    (initial initial' : CPU) (total : Nat) (items : List Event) :=
  ∀ {s s' p n e es}, Prefix l base root work actions node b initial total items s p n (e :: es) →
    Prefix l base root' work' actions' node b initial' total items s' p n (e :: es) →
    EventPublic P Q l base (buffers root work actions (poll s))
      (buffers root' work' actions' (poll s')) (issueEvent (poll s)) (issueEvent (poll s'))
      (dispatch node b e) e.size (n-e.size)

inductive TourPair (l : LinkLayout) (base root work actions root' work' actions' : Word)
    (node : NodeId) (b : Stream) : CPU → CPU → List Event → CPU → CPU → Prop where
  | stop {s s'} : TourPair l base root work actions root' work' actions' node b s s' [] (poll s) (poll s')
  | more {s s' t t' u v e es}
      (one : Crossing l base root work actions s (dispatch node b e) t)
      (two : Crossing l base root' work' actions' s' (dispatch node b e) t')
      (same : EventPair l base (buffers root work actions (poll s))
      (buffers root' work' actions' (poll s')) (issueEvent (poll s)) (issueEvent (poll s')) (dispatch node b e) t t')
      (next : TourPair l base root work actions root' work' actions' node b t t' es u v) :
      TourPair l base root work actions root' work' actions' node b s s' (e :: es) u v

def TourEnd (P : Word → Prop) (l : LinkLayout) (base sp root work actions : Word)
    (node : NodeId) (b : Stream) (s : CPU) (p n : Nat) (es : List Event) (t : CPU) :=
  Drained l base root work actions s (es.map (dispatch node b)) t ∧
    Tour l base sp root work actions node b s p n es t ∧
    Stable P s t ∧ ∃ k r, AfterPoll l base sp work t b k r []

theorem StreamPublic.pair
    (pub : StreamPublic P Q l base root work actions root' work' actions' node b initial initial' total items)
    (g : StreamAccess P l base root work actions node b initial total items) (g' : StreamAccess Q l base root' work' actions' node b initial' total items)
    (prior : Prefix l base root work actions node b initial total items s p n es)
    (prior' : Prefix l base root' work' actions' node b initial' total items s' p n es)
    (h : LoopAt l base sp work s b p n es) (h' : LoopAt l base sp' work' s' b p n es) :
    ∃ u v, TourEnd P l base sp root work actions node b s p n es u ∧
      TourEnd Q l base sp' root' work' actions' node b s' p n es v ∧
      TourPair l base root work actions root' work' actions' node b s s' es u v := by
  induction es generalizing s s' p n with
  | nil =>
    obtain ⟨ran,last⟩ := h.test (g.test prior)
    have fixed : (poll s).reg 23 = s.reg 23 := (loop_effect s base h.pc).2.args 23 (by decide)
    have mem : (poll s).mem = s.mem := (loop_effect s base h.pc).2.memory
    obtain ⟨ran',last'⟩ := h'.test (g'.test prior')
    have fixed' : (poll s').reg 23 = s'.reg 23 := (loop_effect s' base h'.pc).2.args 23 (by decide)
    have mem' : (poll s').mem = s'.mem := (loop_effect s' base h'.pc).2.memory
    exact ⟨_,_,⟨.stop ran,.stop h ran fixed last,fun q _ => by rw [mem],p,n,last⟩,
      ⟨.stop ran',.stop h' ran' fixed' last',fun q _ => by rw [mem'],p,n,last'⟩,.stop⟩
  | cons e es ih =>
    obtain ⟨ran,after⟩ := h.test (g.test prior)
    have fixed : (poll s).reg 23 = s.reg 23 := (loop_effect s base h.pc).2.args 23 (by decide)
    have mem : (poll s).mem = s.mem := (loop_effect s base h.pc).2.memory
    have kept : Stable P s (poll s) := fun q _ => by rw [mem]
    obtain ⟨access,grant⟩ := g.next prior
    obtain ⟨route,choice⟩ := after.select access node
    obtain ⟨ran',after'⟩ := h'.test (g'.test prior')
    have fixed' : (poll s').reg 23 = s'.reg 23 := (loop_effect s' base h'.pc).2.args 23 (by decide)
    have mem' : (poll s').mem = s'.mem := (loop_effect s' base h'.pc).2.memory
    have kept' : Stable Q s' (poll s') := fun q _ => by rw [mem']
    obtain ⟨access',grant'⟩ := g'.next prior'
    obtain ⟨route',choice'⟩ := after'.select access' node
    obtain ⟨t,t',⟨child,frame,returned,loop⟩,⟨child',frame',returned',loop'⟩,same⟩ :=
      choice.pair grant choice' grant' (pub prior prior')
    have one : Crossing l base root work actions s (dispatch node b e) t := ⟨ran,route,child⟩
    have two : Crossing l base root' work' actions' s' (dispatch node b e) t' := ⟨ran',route',child'⟩
    obtain ⟨u,v,⟨path,tour,save,finish⟩,⟨path',tour',save',finish'⟩,next⟩ :=
      ih (.more prior one) (.more prior' two) loop loop'
    exact ⟨u,v,⟨.more one path,.more h after fixed returned choice one tour,
        kept.trans (frame.trans save),finish⟩,
      ⟨.more two path',.more h' after' fixed' returned' choice' two tour',
        kept'.trans (frame'.trans save'),finish'⟩,.more one two same next⟩

end Discv5.Step.RISCV64
