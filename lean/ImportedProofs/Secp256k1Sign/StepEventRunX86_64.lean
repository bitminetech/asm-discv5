import ImportedProofs.Secp256k1Sign.StepHandlerCallX86_64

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

variable {root actions : Word} {c : Command}

def Stable (P : Word → Prop) (s t : Cpu) :=
  ∀ q, P q → t.mem.read q = s.mem.read q

theorem Stable.trans {u : Cpu} (a : Stable P s t) (b : Stable P t u) :
    Stable P s u := fun q hq => (b q hq).trans (a q hq)

/-- A shell event has no child. Every other event crosses a fetched call
and returns through the selected continuation. -/
inductive EventReturn (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (buf : OnDatagram.Buffers)
    (s : Cpu) : Option Command → Cpu → Prop where
  | skip : EventReturn l A base buf s none s
  | call {c : Command} {out : Cpu}
      (run : Called l A base buf s c out)
      (back : BackRun l A base c out (loopHead base out)) :
      EventReturn l A base buf s (some c) (loopHead base out)

structure EventAccess (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root work actions : Word)
    (s t : Cpu) (node : NodeId) (b : Stream) (e : Event) (n : Nat) : Prop where
  text : RecordBuild.Change.covers P base (bytes l).length
  saved : ∀ q, P q → ∀ k < 8, q ≠ s.regs.rsp + 16 + BitVec.ofNat 64 k
  apart : ∀ j < n, ∀ k < 8, position s + BitVec.ofNat 64 j ≠ t.regs.rsp-8 + BitVec.ofNat 64 k
  target : canonical (base+610) = true
  sep : ∀ q, A.executable q → ¬A.writable q
  identity : ∀ c, dispatch node b e = some c → e.kind = 1 → ∀ k : Fin 32,
    RecordBuild.Change.window (invoke l base c t).mem.read (root+72) k.val = node[k].toBitVec
  access : ∀ c, dispatch node b e = some c →
    CallAccess P l A base (buffers root work actions s) t c e.size (n-e.size)

theorem Selected.process (h : Selected l A base sp work s t node b p n e es)
    (g : EventAccess P l A base root work actions s t node b e n) :
    ∃ u, EventReturn l A base (buffers root work actions s) t (dispatch node b e) u ∧
      Stable P s u ∧ limit u = limit s ∧ LoopAt l A base sp work u b (p+e.size) (n-e.size) es := by
  have saved : Stable P s t := by
    intro q hq
    rw [h.path.memory]
    exact Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (g.saved q hq)
  cases chosen : dispatch node b e with
  | none => exact ⟨t,.skip,saved,h.path.stop,h.skip chosen⟩
  | some c =>
    obtain ⟨pc,entry⟩ := h.enter (actions := actions) chosen g.apart (g.identity c chosen)
    obtain ⟨out,run,frame,installed⟩ :=
      (g.access c chosen).run g.text pc h.code h.live entry
    obtain ⟨back,loop⟩ := h.resume frame installed g.target g.sep
    exact ⟨_,.call run back,saved.trans (fun q hq => frame.kept q hq),frame.stop.trans h.path.stop,loop⟩

end Discv5.Step.X86_64
