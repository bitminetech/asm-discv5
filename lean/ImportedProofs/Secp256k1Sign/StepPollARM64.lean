import ImportedProofs.Secp256k1Sign.StepPacketResumeARM64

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

/-- Register and cursor invariant for the committed event loop. -/
structure LoopAt (l : LinkLayout) (base sp work : Word) (s : State)
    (b : Stream) (p n : Nat) (es : List Event) : Prop where
  pc : s.pc = base+560
  stack : s.sp = sp
  scratch : s.readReg64 (.gpr 22) = work
  live : s.status = .Running
  code : (image l base).CodeLoaded s.mem
  cursor : Cursor s.mem.read8 (position s) (limit s) b p n es

def poll (s : State) := runDecoded loopCode s

def Polled (l : LinkLayout) (base : Word) (s t : State) :=
  Run l base s (decodedEvents loopCode s) t

structure AfterPoll (l : LinkLayout) (base sp work : Word) (s : State)
    (b : Stream) (p n : Nat) (es : List Event) : Prop where
  pc : s.pc = base + (if es = [] then 660 else 568)
  stack : s.sp = sp
  scratch : s.readReg64 (.gpr 22) = work
  live : s.status = .Running
  code : (image l base).CodeLoaded s.mem
  cursor : Cursor s.mem.read8 (position s) (limit s) b p n es

theorem LoopAt.test (h : LoopAt l base sp work s b p n es)
    :
    Polled l base s (poll s) ∧ AfterPoll l base sp work (poll s) b p n es := by
  obtain ⟨ran,code,kept,cur,pc⟩ := loop_fetch h.pc h.cursor h.live h.code
  exact ⟨ran,pc,kept.stack.trans h.stack,(kept.args 22 (by decide)).trans h.scratch,
    kept.live.trans h.live,code,cur⟩

end Discv5.Step.ARM64
