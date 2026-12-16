import ImportedProofs.Discv5PacketEncode.RISCV64MaskStage
import ImportedProofs.Discv5PacketEncode.RISCV64SealStage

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

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


open Discv5.Reseed.RISCV64


theorem same_peer_end {layout : TranslatedMemory} {ordinary : Address → Prop}
    {t u : Discv5.LogDistance.RISCV64.Machine} {peers xs ys}
    (left : PeerLocalPath layout ordinary s peers xs t)
    (right : PeerLocalPath layout ordinary s peers ys u) : t = u := by
  induction left generalizing ys u with
  | nil => cases right; rfl
  | cons step _ _ ih =>
    cases right with
    | cons step' _ rest =>
      have nextEq := (EStateM.Result.ok.inj (step.symm.trans step')).2
      cases nextEq
      exact ih rest

end Discv5.PacketEncode.RISCV64
