import ImportedProofs.Secp256k1Sign.StepAgendaARM64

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

open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect)
def tailEdge (wake : Bool) : Edge := if wake then .wakeup else .timers

def beforeTail (wake : Bool) : Nat := if wake then 668 else 660

def tailMove : List Instr :=
  [mov .x0 (.gpr 22)]

def placed (s : State) := runDecoded tailMove s

theorem tail_fragment (l : LinkLayout) (wake : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake)) :
    Fragment l base s tailMove := by
  cases wake
  · exact .atIndex l 165 _ rfl (by decide +kernel) pc
  · exact .atIndex l 167 _ rfl (by decide +kernel) pc

theorem placed_effect (s : State) :
    placed s =
      (s.writeReg64 .x0 (s.readReg64 (.gpr 22))).advancePC := move_effect s 0 22

def Moved (l : LinkLayout) (base : Word) (s : State) :=
  Run l base s (decodedEvents tailMove s) (placed s)

theorem placed_run (wake : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    Moved l base s ∧ (image l base).CodeLoaded (placed s).mem := by
  have path := tail_fragment l wake pc
  have ok : (placed s).status = .Running := by rw [placed_effect];exact live
  have ran := path.run code ok
  exact ⟨ran,ran.keeps_code code⟩

end Discv5.Step.ARM64
