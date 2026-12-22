import ImportedProofs.Secp256k1Sign.StepPollRISCV64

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

def issueEvent (s : CPU) := execute (dispatchOps s) s

def Dispatched (l : LinkLayout) (base : Word) (s t : CPU) :=
  Run l base s (dispatchOps s) t ∧
    (∃ block : List Site, block.length = (dispatchOps s).length ∧ LogicalLocalPath l base s block t)

def ItemAccess (s : CPU) := Ready (dispatchOps s) s

structure Selected (l : LinkLayout) (base sp work : Word) (s t : CPU) (node : NodeId)
    (b : Stream) (p n : Nat) (e : Event) (es : List Event) : Prop where
  stack : t.reg 2 = sp
  scratch : t.reg 20 = work
  code : Installed l base t
  path : Routed base s t
  data : DispatchData t.mem.read8 node b p n e es (s.reg 22) (t.reg 23) (t.reg 22)
    t.pc (t.reg 11) base site 444

theorem AfterPoll.select (h : AfterPoll l base sp work s b p n (e :: es))
    (g : ItemAccess s) (node : NodeId) :
    Dispatched l base s (issueEvent s) ∧
      Selected l base sp work s (issueEvent s) node b p n e es := by
  have pc : s.pc = base+448 := by simpa using h.pc
  obtain ⟨run,code,replay,path,data⟩ := dispatch_fetch pc h.cursor node h.code g
  exact ⟨⟨run,replay⟩,path.stack.trans h.stack,path.context.trans h.scratch,code,path,data⟩

theorem Selected.skip (h : Selected l base sp work s t node b p n e es)
    (shell : dispatch node b e = none) :
    LoopAt l base sp work t b (p+e.size) (n-e.size) es := by
  refine ⟨?_,h.stack,h.scratch,h.code,h.data.remaining⟩
  rw [h.data.target,shell]
  rfl

end Discv5.Step.RISCV64
