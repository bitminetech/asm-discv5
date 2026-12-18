import Equal.Discv5MessageDecryptARM64
import ImportedProofs.Discv5OnMessagePacket.Handoff
import ImportedProofs.Discv5OnMessagePacket.ARM64OpenEntry

import ImportedProofs.Discv5OnMessagePacket.OpenKeep

namespace Discv5.MessageDecrypt.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (CallAccess)
open SendMessage (Layout)
open Discv5.OnMessagePacket (packetList Decoded Encrypted Outcome attempt outcome)

open OnMessagePacket (Retained OpenKeep callSP retained_outside)

theorem open_held {l : Layout} {d : SendMessage.Input} {s out : State}
    (v : l.Valid d) (ptr : s.sp = callSP l)
    (frame : ∀ q, ¬(wrapperStack s).Contains q → ¬l.plaintext.Contains q →
      out.mem.cells q = s.mem.cells q) :
    OpenKeep l s.mem out.mem := by
  intro q h text
  have below : ¬(wrapperStack s).Contains q :=
    retained_outside v (depth := 2944) (by decide) ptr h
  exact read8_of_cell q (frame q below text)

end Discv5.MessageDecrypt.ARM64
