import ImportedProofs.Secp256k1Sign.StepPacketResumeX86_64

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

/-- Register and cursor invariant for the committed event loop. -/
structure LoopAt (l : LinkLayout) (A : Crypto.Baseline.Authority) (base sp work : Word) (s : Cpu)
    (b : Stream) (p n : Nat) (es : List Event) : Prop where
  pc : s.rip = base+610
  stack : s.regs.rsp = sp
  scratch : s.regs.r13 = work
  live : s.ms = none
  code : Installed l A.executable base s
  cursor : Cursor s.mem.read (position s) (limit s) b p n es

def poll (s : Cpu) := execute loopCode s

def Polled (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s t : Cpu) :=
  Run l A.executable base s loopCode t ∧ (∃ events, Replay A s loopCode events t)

structure AfterPoll (l : LinkLayout) (A : Crypto.Baseline.Authority) (base sp work : Word) (s : Cpu)
    (b : Stream) (p n : Nat) (es : List Event) : Prop where
  pc : s.rip = base + (if es = [] then 692 else 616)
  stack : s.regs.rsp = sp
  scratch : s.regs.r13 = work
  live : s.ms = none
  code : Installed l A.executable base s
  cursor : Cursor s.mem.read (position s) (limit s) b p n es

structure PollAccess (A : Crypto.Baseline.Authority) (base : Word) (s : Cpu) : Prop where
  target : canonical (base+692) = true
  sep : ∀ p, A.executable p → ¬A.writable p
  data : DataGrants A loopCode s

theorem LoopAt.test (h : LoopAt l A base sp work s b p n es)
    (g : PollAccess A base s) :
    Polled l A base s (poll s) ∧ AfterPoll l A base sp work (poll s) b p n es := by
  obtain ⟨ran,tr,code,live,_,regs,_,cur,pc⟩ :=
    loop_fetch h.pc h.cursor h.live g.target h.code g.sep g.data
  exact ⟨⟨ran,tr⟩,pc,(congrArg (fun r => r.rsp) regs).trans h.stack,
    (congrArg (fun r => r.r13) regs).trans h.scratch,live,code,cur⟩

end Discv5.Step.X86_64
