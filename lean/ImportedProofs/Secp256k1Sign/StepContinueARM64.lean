import ImportedProofs.Secp256k1Sign.StepSelectedARM64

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

variable {x : State} {c : Command} {root actions : Word}

def buffers (root work actions : Word) (s : State) : OnDatagram.Buffers :=
  ⟨work,root,actions,position s⟩

theorem Selected.enter (h : Selected l base sp work s t node b p n e es)
    (chosen : dispatch node b e = some c)
    (id : e.kind = 1 → ∀ k : Fin 32,
      RecordBuild.Change.window (invoke l base c t).mem.read8 (root+72) k.val = node[k].toBitVec) :
    t.pc = base + BitVec.ofNat 64 (site (commandEdge c)) ∧
      Entered l base (buffers root work actions s) c e.size (invoke l base c t) :=
  h.path.enter l (buf := buffers root work actions s) h.data chosen
    (h.path.context.symm.trans h.scratch) id

def BackRun (l : LinkLayout) (base : Word) (c : Command) (s t : State) :=
  Run l base s (decodedEvents (backCode c) s) t

theorem Selected.resume (h : Selected l base sp work s t node b p n e es)
    (frame : HandlerFrame P base c t x (n-e.size)) (code : (image l base).CodeLoaded x.mem) :
    BackRun l base c x (loopHead base x) ∧
      LoopAt l base sp work (loopHead base x) b (p+e.size) (n-e.size) es := by
  obtain ⟨pc,stack,scratch,cur⟩ := frame.remaining h.data.remaining
  have run := frame.jump code
  exact ⟨run,pc,stack.trans h.stack,scratch.trans h.scratch,
    frame.live,run.keeps_code code,cur⟩

end Discv5.Step.ARM64
