import ImportedProofs.Secp256k1Sign.StepLeaveCodeARM64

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


def success (s : State) := runDecoded successOps s

def Succeeded (l : LinkLayout) (base : Word) (s : State) :=
  Run l base s (decodedEvents successOps s) (success s)

theorem success_effect (pc : s.pc = base+676) :
    (success s).pc = base+680 ∧ ((success s).readReg64 .x0) = 0 ∧
    (success s).sp = s.sp ∧ (success s).mem = s.mem ∧ (success s).status = s.status := by
  change s.pc + 4 = _ ∧ _
  exact ⟨by rw [pc,BitVec.add_assoc];rfl,rfl,rfl,rfl,rfl⟩

theorem success_run (pc : s.pc = base+676)
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    Succeeded l base s ∧ (image l base).CodeLoaded (success s).mem := by
  have path := success_fragment l pc
  have ok : (success s).status = .Running := (success_effect pc).2.2.2.2.trans live
  have ran := path.run code ok
  exact ⟨ran,ran.keeps_code code⟩

end Discv5.Step.ARM64
