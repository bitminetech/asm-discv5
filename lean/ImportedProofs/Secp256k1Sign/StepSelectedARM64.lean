import ImportedProofs.Secp256k1Sign.StepPollARM64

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

def issueEvent (s : State) := runDecoded (dispatchOps s) s

def Dispatched (l : LinkLayout) (base : Word) (s t : State) :=
  Run l base s (decodedEvents (dispatchOps s) s) t

structure ItemAccess (s : State) : Prop where
  size : s.mem.canRead (position s) 8 = true
  kind : s.mem.canRead (position s+8) 8 = true

structure Selected (l : LinkLayout) (base sp work : Word) (s t : State) (node : NodeId)
    (b : Stream) (p n : Nat) (e : Event) (es : List Event) : Prop where
  stack : t.sp = sp
  scratch : t.readReg64 (.gpr 22) = work
  live : t.status = .Running
  code : (image l base).CodeLoaded t.mem
  path : Routed base s t
  data : DispatchData t.mem.read8 node b p n e es (position s) (limit t) (position t)
    t.pc (t.readReg64 .x1) base site 560

theorem AfterPoll.select (h : AfterPoll l base sp work s b p n (e :: es))
    (g : ItemAccess s) (node : NodeId) :
    Dispatched l base s (issueEvent s) ∧
      Selected l base sp work s (issueEvent s) node b p n e es := by
  have pc : s.pc = base+568 := by simpa using h.pc
  obtain ⟨run,code,path,data⟩ := dispatch_fetch pc g.size g.kind h.cursor node h.live h.code
  exact ⟨run,path.stack.trans h.stack,path.context.trans h.scratch,path.live.trans h.live,code,path,data⟩

theorem Selected.skip (h : Selected l base sp work s t node b p n e es)
    (shell : dispatch node b e = none) :
    LoopAt l base sp work t b (p+e.size) (n-e.size) es := by
  refine ⟨?_,h.stack,h.scratch,h.live,h.code,h.data.remaining⟩
  rw [h.data.target,shell]
  rfl

end Discv5.Step.ARM64
