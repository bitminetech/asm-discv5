import ImportedProofs.Secp256k1Sign.StepHandlerCallARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {root actions : Word} {c : Command}

def Stable (P : Word → Prop) (s t : State) :=
  ∀ q, P q → t.mem.read8 q = s.mem.read8 q

theorem Stable.trans {u : State} (a : Stable P s t) (b : Stable P t u) :
    Stable P s u := fun q hq => (b q hq).trans (a q hq)

/-- A shell event has no child. Every other event crosses a fetched call
and returns through the selected continuation. -/
inductive EventReturn (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (s : State) : Option Command → State → Prop where
  | skip : EventReturn l base buf s none s
  | call {c : Command} {out : State}
      (run : Called l base buf s c out)
      (back : BackRun l base c out (loopHead base out)) :
      EventReturn l base buf s (some c) (loopHead base out)

structure EventAccess (P : Word → Prop) (l : LinkLayout) (base root work actions : Word)
    (s t : State) (node : NodeId) (b : Stream) (e : Event) (n : Nat) : Prop where
  text : Protects P l base
  identity : ∀ c, dispatch node b e = some c → e.kind = 1 → ∀ k : Fin 32,
    RecordBuild.Change.window (invoke l base c t).mem.read8 (root+72) k.val = node[k].toBitVec
  access : ∀ c, dispatch node b e = some c →
    CallAccess P l base (buffers root work actions s) t c e.size (n-e.size)

theorem Selected.process (h : Selected l base sp work s t node b p n e es)
    (g : EventAccess P l base root work actions s t node b e n) :
    ∃ u, EventReturn l base (buffers root work actions s) t (dispatch node b e) u ∧
      Stable P s u ∧ limit u = limit s ∧ LoopAt l base sp work u b (p+e.size) (n-e.size) es := by
  have saved : Stable P s t := by
    intro q hq
    rw [h.path.memory]
  cases chosen : dispatch node b e with
  | none => exact ⟨t,.skip,saved,h.path.stop,h.skip chosen⟩
  | some c =>
    obtain ⟨pc,entry⟩ := h.enter (actions := actions) chosen (g.identity c chosen)
    obtain ⟨out,run,frame,installed⟩ :=
      (g.access c chosen).run g.text pc h.code h.live entry
    obtain ⟨back,loop⟩ := h.resume frame installed
    exact ⟨_,.call run back,saved.trans (fun q hq => frame.kept q hq),frame.stop.trans h.path.stop,loop⟩

end Discv5.Step.ARM64
