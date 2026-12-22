import ImportedProofs.Secp256k1Sign.StepTailCallX86_64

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

variable {wake : Bool}

structure TailAccess (A : Crypto.Baseline.Authority) (l : LinkLayout) (base : Word)
    (wake : Bool) (s : Cpu) : Prop where
  sep : ∀ q, A.executable q → ¬A.writable q
  target : canonical (base + BitVec.ofInt 64 (targetOffset l (tailEdge wake))) = true
  slot : ∀ k < 8, let a := s.regs.rsp-8 + BitVec.ofNat 64 k
    canonical a = true ∧ A.writable a

structure TailJump (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (wake : Bool) (s : Cpu) : Prop where
  setup : Moved l A base s
  entry : TailArgument l base wake s (tailEntry l base wake s)
  access : TailAccess A l base wake s
  fetch : Fetched A.executable (placed s) (branch l (tailEdge wake))
  call : step (branch l (tailEdge wake)) (placed s) = tailEntry l base wake s

theorem tail_jump (pc : s.rip = base + BitVec.ofNat 64 (beforeTail wake))
    (code : Installed l A.executable base s) (live : s.ms = none)
    (g : TailAccess A l base wake s) :
    TailJump l A base wake s := by
  obtain ⟨move,loaded⟩ := placed_run wake pc code live g.sep
  have entry := tail_argument l pc live
  have ip := placed_site pc live
  have run : (placed s).ms = none := by rw [placed_effect s live];exact live
  exact ⟨move,entry,g,loaded.instruction (n := site (tailEdge wake)) ip
    (call_decoded l (tailEdge wake)).1,call_effect l (tailEdge wake) base (placed s) run ip g.target⟩

end Discv5.Step.X86_64
