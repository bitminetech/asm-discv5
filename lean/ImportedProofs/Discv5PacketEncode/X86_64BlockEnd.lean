import ImportedProofs.Discv5PacketEncode.X86_64BlockUnique
import ImportedProofs.Discv5PacketEncode.X86_64HeaderCost
import ImportedProofs.Discv5PacketEncode.X86_64Supply
import ImportedProofs.Discv5PacketEncode.X86_64SealChoice
import ImportedProofs.Discv5PacketEncode.X86_64ExitRun

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


variable {t u v : Cpu}

theorem header_unique {ps xs ys}
    (rel : Relocations base p calls)
    (one : HeaderRun (HeaderBlock base p calls g l f i a text) ps s xs t)
    (two : HeaderRun (HeaderBlock base p calls g l f i a text) ps s ys u) : t = u := by
  induction one generalizing ys u with
  | done => cases two; rfl
  | step h _ ih =>
    cases two with
    | step k rest =>
      cases h.replay.unique k.replay (h.local_length.trans k.local_length.symm)
        ((h.child_key rel).trans (k.child_key rel).symm)
      exact ih rest

theorem SupplyBlock.unique {j e d}
    (one : SupplyBlock base p calls g l f i a j s e t)
    (two : SupplyBlock base p calls g l f i a j s d u) : t = u :=
  one.replay.unique two.replay (by rw [one.ops,two.ops]) (one.key.trans two.key.symm)

theorem DecisionRun.unique {xs ys}
    (one : DecisionRun base p calls g l f i a s xs t)
    (two : DecisionRun base p calls g l f i a s ys u) : t = u :=
  (one.path.same_length two.path (by rw [one.trace,two.trace])).1

theorem SuccessExit.unique {xs ys}
    (one : SuccessExit p calls f s v xs t)
    (two : SuccessExit p calls f s v ys u) : t = u :=
  (one.path.same_length two.path (by rw [one.trace,two.trace])).1

end Discv5.PacketEncode.X86_64
