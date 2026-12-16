import ImportedProofs.Discv5PacketEncode.RISCV64HeaderCost
import ImportedProofs.Discv5PacketEncode.RISCV64Contract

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

open Discv5.LogDistance.RISCV64 (Site)

/-- Instruction stream paired with its fetched address, recorded as the
    linked site's displacement from the common image base. -/
def fetches (ops : LocalTrace) : List Site :=
  ops.map Prod.snd

theorem fetches_append (xs ys : LocalTrace) :
    fetches (xs ++ ys) = fetches xs ++ fetches ys :=
  List.map_append

variable {i' : Input} {a' : Authdata} {t u v : Machine}

theorem HeaderBlock.fetches_eq {j e d}
    (one : HeaderBlock linked p base stop l f i a text j s e t)
    (two : HeaderBlock linked p base stop l f i' a' text j u d v) :
    fetches e.localOps = fetches d.localOps := by
  cases one.plan with
  | field first _ =>
    cases first <;> cases two.plan with
    | field second _ => cases second; rfl
  | _ =>
    cases two.plan with
    | field second _ => cases second
    | _ => rfl

theorem header_fetches {ps es ds}
    (left : HeaderRun (HeaderBlock linked p base stop l f i a text) ps s es t)
    (right : HeaderRun (HeaderBlock linked p base stop l f i' a' text) ps u ds v) :
    es.map (fun b => fetches b.localOps) = ds.map (fun b => fetches b.localOps) := by
  induction left generalizing u ds v with
  | done => cases right; rfl
  | step h _ ih =>
    cases right with
    | step k rest =>
      exact congrArg₂ List.cons (h.fetches_eq k) (ih rest)

end Discv5.PacketEncode.RISCV64
