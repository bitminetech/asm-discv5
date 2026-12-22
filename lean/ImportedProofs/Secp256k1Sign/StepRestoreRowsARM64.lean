import ImportedProofs.Secp256k1Sign.StepAdvancesARM64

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


def restoreRows (p : Word) : ReadRows :=
  let pair (a : Word) : List DataAccess := [⟨false,a,8⟩,⟨false,a+8,8⟩]
  [pair (p+80),pair (p+64),pair (p+48),pair (p+32),pair (p+16),pair p,[]]

theorem restore_data (access : ExitAccess s t) :
    cursorData leaveOps t = restoreRows t.sp := by
  have aligned : t.spAligned = true := by simp [State.spAligned,access.aligned]
  rw [decoded_cursor_data,leaveOps,RecordChange.ARM64.leave,Crypto.HMACSHA256.ARM64.restore_code_events t 96 aligned access.reads]
  rfl

end Discv5.Step.ARM64
