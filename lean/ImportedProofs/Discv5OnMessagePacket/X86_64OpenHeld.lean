import Equal.Discv5MessageDecryptX86_64
import ImportedProofs.Discv5OnMessagePacket.Handoff
import ImportedProofs.Discv5OnMessagePacket.X86_64OpenEntry

import ImportedProofs.Discv5OnMessagePacket.OpenKeep

namespace Discv5.MessageDecrypt.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay)
open SendMessage (Layout)
open Discv5.OnMessagePacket (packetList Decoded Encrypted Outcome attempt outcome)

open OnMessagePacket (Retained OpenKeep callSP retained_outside)

theorem open_held {l : Layout} {d : SendMessage.Input} {s out : Cpu}
    (v : l.Valid d) (ptr : s.regs.rsp = callSP l)
    (frame : ∀ q, ¬(wrapperStack s).Contains q → ¬l.plaintext.Contains q →
      out.mem.read q = s.mem.read q) :
    OpenKeep l (byteView s.mem) (byteView out.mem) := by
  intro q h text
  have below : ¬(wrapperStack s).Contains q :=
    retained_outside v (depth := 2912) (by decide) ptr h
  exact frame q below text

end Discv5.MessageDecrypt.X86_64
