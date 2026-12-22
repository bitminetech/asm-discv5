import ImportedProofs.Secp256k1Sign.StepBudgetDataARM64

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


open Crypto.HMACSHA256.ARM64 (decodedEvents_append save_code_events)

def saveRows (sp : Word) : ReadRows :=
  let dst := sp-96
  let pair (a : Word) : List DataAccess := [⟨true,a,8⟩,⟨true,a+8,8⟩]
  [pair dst,[],pair (dst+16),pair (dst+32),pair (dst+48),pair (dst+64),pair (dst+80),
    [],[],[],[],[],[]]

theorem save_rows (h : Begin l base s) :
    cursorData prepare s = saveRows s.sp := by
  have a := h.frame
  rw [decoded_cursor_data,prepare,decodedEvents_append,
    save_code_events s 96 a.aligned a.frameAligned a.saved]
  rfl

end Discv5.Step.ARM64
