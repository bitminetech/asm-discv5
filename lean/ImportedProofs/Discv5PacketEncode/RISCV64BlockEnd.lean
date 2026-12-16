import ImportedProofs.Discv5PacketEncode.RISCV64BlockUnique
import ImportedProofs.Discv5PacketEncode.RISCV64HeaderCost
import ImportedProofs.Discv5PacketEncode.RISCV64Supply
import ImportedProofs.Discv5PacketEncode.RISCV64SealChoice
import ImportedProofs.Discv5PacketEncode.RISCV64ExitRun

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


variable {t u v : Machine}

theorem header_unique {ps xs ys}
    (one : HeaderRun (HeaderBlock linked p base stop l f i a text) ps s xs t)
    (two : HeaderRun (HeaderBlock linked p base stop l f i a text) ps s ys u) : t = u := by
  induction one generalizing ys u with
  | done => cases two; rfl
  | step h _ ih =>
    cases two with
    | step k rest =>
      cases h.replay.unique k.replay (h.local_length.trans k.local_length.symm)
        ((h.child_key).trans (k.child_key).symm)
      exact ih rest

theorem SupplyBlock.unique {j e d}
    (one : SupplyBlock linked p base stop l f i a j s e t)
    (two : SupplyBlock linked p base stop l f i a j s d u) : t = u :=
  one.replay.unique two.replay (by rw [one.ops,two.ops]) (one.key.trans two.key.symm)

theorem DecisionRun.unique {xs ys}
    (one : DecisionRun linked p base stop l f i a s xs t)
    (two : DecisionRun linked p base stop l f i a s ys u) : t = u :=
  (one.path.same_length two.path (by rw [one.trace,two.trace])).1

theorem SuccessExit.unique {xs ys}
    (one : SuccessExit linked base f s v xs t)
    (two : SuccessExit linked base f s v ys u) : t = u :=
  (one.path.same_length two.path (by rw [one.trace,two.trace])).1

end Discv5.PacketEncode.RISCV64
