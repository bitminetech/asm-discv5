import ImportedProofs.Secp256k1Sign.StepFinishARM64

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

def successOps : List Instr := [.moveWide .W64 .MOVZ .x0 0 0]
def leaveOps := RecordChange.ARM64.leave

theorem success_fragment (l : LinkLayout) (pc : s.pc = base+676) :
    Fragment l base s successOps :=
  .atIndex l 169 _ rfl (by decide +kernel) pc

theorem leave_fragment (l : LinkLayout) (pc : s.pc = base+680) :
    Fragment l base s leaveOps :=
  .atIndex l 170 _ rfl (by decide +kernel) pc

end Discv5.Step.ARM64
