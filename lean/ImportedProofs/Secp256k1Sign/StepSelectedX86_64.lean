import ImportedProofs.Secp256k1Sign.StepPollX86_64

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

def issueEvent (s : Cpu) := execute (dispatchOps s) s

def Dispatched (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s t : Cpu) :=
  Run l A.executable base s (dispatchOps s) t ∧ (∃ events, Replay A s (dispatchOps s) events t)

structure ItemAccess (A : Crypto.Baseline.Authority) (base : Word) (s : Cpu) (n : Nat) : Prop where
  safe : ChoiceTargets base
  apart : ∀ j < n, ∀ k < 8, position s + BitVec.ofNat 64 j ≠ s.regs.rsp + 16 + BitVec.ofNat 64 k
  sep : ∀ p, A.executable p → ¬A.writable p
  data : DataGrants A (dispatchOps s) s

structure Selected (l : LinkLayout) (A : Crypto.Baseline.Authority) (base sp work : Word) (s t : Cpu) (node : NodeId)
    (b : Stream) (p n : Nat) (e : Event) (es : List Event) : Prop where
  stack : t.regs.rsp = sp
  scratch : t.regs.r13 = work
  live : t.ms = none
  code : Installed l A.executable base t
  path : Routed base s t
  data : DispatchData t.mem.read node b p n e es (position s) (limit t) (position t)
    t.rip (t.regs.rsi) base site 610

theorem AfterPoll.select (h : AfterPoll l A base sp work s b p n (e :: es))
    (g : ItemAccess A base s n) (node : NodeId) :
    Dispatched l A base s (issueEvent s) ∧
      Selected l A base sp work s (issueEvent s) node b p n e es := by
  have pc : s.rip = base+616 := by simpa using h.pc
  obtain ⟨run,code,replay,path,data⟩ :=
    dispatch_fetch pc h.live g.safe h.cursor node g.apart h.code g.sep g.data
  exact ⟨⟨run,replay⟩,path.stack.trans h.stack,path.context.trans h.scratch,path.live,code,path,data⟩

theorem Selected.skip (h : Selected l A base sp work s t node b p n e es)
    (shell : dispatch node b e = none) :
    LoopAt l A base sp work t b (p+e.size) (n-e.size) es := by
  refine ⟨?_,h.stack,h.scratch,h.live,h.code,h.data.remaining⟩
  rw [h.data.target,shell]
  rfl

end Discv5.Step.X86_64
