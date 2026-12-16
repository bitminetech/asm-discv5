import ImportedProofs.Discv5PacketEncode.RISCV64HeaderFetch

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


variable {i' : Input} {a' : Authdata} {t u v : Machine}

theorem SupplyBlock.fetches_eq {j e d}
    (left : SupplyBlock linked p base stop l f i a j s e t)
    (right : SupplyBlock linked p base stop l f i' a' j u d v) :
    fetches e.localOps = fetches d.localOps := by
  rw [left.ops,right.ops]
  cases j <;>
    simp only [supplyOps,fetches,List.map_append,aadListTrace,plainListTrace,maskListTrace,
      toMaskTrace,wireListTrace,fieldSetupTrace,wireIVTrace,fromMaskTrace,sealedTrace,
      List.map_cons,List.map_nil]

theorem DecisionRun.fetches_eq {xs ys}
    (flag : i.flag = i'.flag)
    (left : DecisionRun linked p base stop l f i a s xs t)
    (right : DecisionRun linked p base stop l f i' a' u ys v) :
    fetches xs = fetches ys := by
  rw [left.trace,right.trace]
  simp only [decisionOps,choiceOps,flag]
  split <;> simp only [fetches, List.map_append,tailSlotTrace,cipherListTrace,List.map_cons,List.map_nil]

theorem SuccessExit.fetches_eq {xs ys} {first second : Machine}
    (left : SuccessExit linked base f first s xs t)
    (right : SuccessExit linked base f second u ys v) :
    fetches xs = fetches ys := by
  rw [left.trace,right.trace]
  simp only [fetches,successOps,exitTrace,restoreTrace,releaseTrace,List.map_append,List.map_map,
    Function.comp_def,List.map_cons,List.map_nil]

end Discv5.PacketEncode.RISCV64
