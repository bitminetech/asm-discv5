import ImportedProofs.Secp256k1Sign.StepTailCallARM64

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

variable {wake : Bool}


structure TailJump (l : LinkLayout) (base : Word) (wake : Bool) (s : State) : Prop where
  setup : Moved l base s
  entry : TailArgument l base wake s (tailEntry l base wake s)
  call : Run l base (placed s) (decodedEvents [branch l (tailEdge wake)] (placed s))
    (tailEntry l base wake s)

theorem tail_jump (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    TailJump l base wake s := by
  obtain ⟨move,loaded⟩ := placed_run wake pc code live
  have entry := tail_argument l pc live
  have ip := placed_site pc
  have run : (placed s).status = .Running := by rw [placed_effect];exact live
  have jump := branch_run l (tailEdge wake) base (placed s) ip loaded run
  rw [call_effect l (tailEdge wake) base (placed s) ip] at jump
  exact ⟨move,entry,jump⟩

end Discv5.Step.ARM64
