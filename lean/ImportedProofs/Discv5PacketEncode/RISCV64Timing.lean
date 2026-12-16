import ImportedProofs.Discv5PacketEncode.RISCV64Observation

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


/-- The scalar timing profile permits integer moves and arithmetic,
    immediate shifts, ordinary loads and stores, and control transfers.
    Addresses and control flow are charged through the public observation. -/
def fixedLatency (i : Discv5.LogDistance.RISCV64.Site) : Bool :=
  match i.scalar with
  | .UTYPE (_,_,.LUI) | .UTYPE (_,_,.AUIPC) | .ITYPE (_,_,_,.ADDI)
  | .RTYPE (_,_,_,.ADD) | .SHIFTIOP (_,_,_,.SRLI)
  | .BTYPE (_,_,_,.BEQ) | .BTYPE (_,_,_,.BNE) | .BTYPE (_,_,_,.BLTU)
  | .JAL _ | .JALR _ | .LOAD _ | .STORE _ => true
  | _ => false

theorem code_timing : (sites linked).all fixedLatency = true := by
  cases linked <;> rfl

variable {peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick tick' : Nat}
    {t u v : Machine} {i' : Input}

theorem Execution.cost_eq (cost : Observation → Nat) {tr tr' : History}
    (copy : Equal Copy.RISCV64.requirements) (store : Equal StoreBE.RISCV64.requirements)
    (entry : Entry linked p base l f i text s) (entry' : Entry linked p base l f i' text u)
    (place : link s = link u)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution linked p base l f i text peer tick s tr t)
    (right : Execution linked p base l f i' text peer' tick' u tr' v) :
    cost (tr.observe (checkTrace linked p base l s i)) =
      cost (tr'.observe (checkTrace linked p base l u i')) :=
  congrArg cost (left.observe_eq copy store entry entry' place flag message right)

end Discv5.PacketEncode.RISCV64
