import ImportedProofs.Secp256k1Sign.StepSelectedX86_64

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

variable {x : Cpu} {c : Command} {root actions : Word}

def buffers (root work actions : Word) (s : Cpu) : OnDatagram.Buffers :=
  ⟨work,root,actions,position s⟩

theorem Selected.enter (h : Selected l A base sp work s t node b p n e es)
    (chosen : dispatch node b e = some c)
    (apart : ∀ j < n, ∀ k < 8, position s + BitVec.ofNat 64 j ≠ t.regs.rsp-8 + BitVec.ofNat 64 k)
    (id : e.kind = 1 → ∀ k : Fin 32,
      RecordBuild.Change.window (invoke l base c t).mem.read (root+72) k.val = node[k].toBitVec) :
    t.rip = base + BitVec.ofNat 64 (site (commandEdge c)) ∧
      Entered l base (buffers root work actions s) c e.size (invoke l base c t) :=
  h.path.enter l (buf := buffers root work actions s) h.data chosen
    (h.path.context.symm.trans h.scratch) apart id

def BackRun (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (c : Command) (s t : Cpu) :=
  Run l A.executable base s (backCode c) t ∧ (∃ events, Replay A s (backCode c) events t)

theorem Selected.resume (h : Selected l A base sp work s t node b p n e es)
    (frame : HandlerFrame P base c t x (n-e.size)) (code : Installed l A.executable base x)
    (target : canonical (base+610) = true) (sep : ∀ q, A.executable q → ¬A.writable q) :
    BackRun l A base c x (loopHead base x) ∧
      LoopAt l A base sp work (loopHead base x) b (p+e.size) (n-e.size) es := by
  obtain ⟨pc,stack,scratch,cur⟩ := frame.remaining h.data.remaining
  obtain ⟨run,tr,installed⟩ := frame.jump code target sep
  exact ⟨⟨run,tr⟩,pc,stack.trans h.stack,scratch.trans h.scratch,
    frame.live,installed,cur⟩

end Discv5.Step.X86_64
