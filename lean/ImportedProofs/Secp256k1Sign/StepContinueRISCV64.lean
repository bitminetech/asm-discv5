import ImportedProofs.Secp256k1Sign.StepSelectedRISCV64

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

variable {x : CPU} {c : Command} {root actions : Word}

def buffers (root work actions : Word) (s : CPU) : OnDatagram.Buffers :=
  ⟨work,root,actions,s.reg 22⟩

theorem Selected.enter (h : Selected l base sp work s t node b p n e es)
    (chosen : dispatch node b e = some c)
    (id : e.kind = 1 → ∀ k : Fin 32,
      RecordBuild.Change.window (invoke l base c t).mem.read8 (root+72) k.val = node[k].toBitVec) :
    t.pc = base + BitVec.ofNat 64 (site (commandEdge c)) ∧
      Entered l base (buffers root work actions s) c e.size (invoke l base c t) :=
  h.path.enter l (buf := buffers root work actions s) h.data chosen
    (h.path.context.symm.trans h.scratch) id

def BackRun (l : LinkLayout) (base : Word) (c : Command) (s t : CPU) :=
  Run l base s ((backCode c).map ordinary) t ∧
    (∃ block : List Site, block.length = ((backCode c).map ordinary).length ∧ LogicalLocalPath l base s block t)

theorem Selected.resume (h : Selected l base sp work s t node b p n e es)
    (frame : HandlerFrame P base c t x (n-e.size)) (code : Installed l base x) :
    BackRun l base c x (loopHead base x) ∧
      LoopAt l base sp work (loopHead base x) b (p+e.size) (n-e.size) es := by
  obtain ⟨pc,stack,scratch,cur⟩ := frame.remaining h.data.remaining
  obtain ⟨run,tr,installed⟩ := frame.jump code
  exact ⟨⟨run,tr⟩,pc,stack.trans h.stack,scratch.trans h.scratch,
    installed,cur⟩

end Discv5.Step.RISCV64
