import ImportedProofs.Discv5PacketEncode.RISCV64HeaderKey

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


def headerLocal : HeaderPoint → Nat
  | .iv => 4
  | .protocol => 4
  | .version => 4
  | .nonce => 4
  | .width => 5
  | .identity => 2
  | .sender => 3
  | .afterSender => 2
  | .authWidths => 4
  | .signature => 4
  | .ephemeral => 3
  | .record => 5
  | .skip => 1
  | .idNonce => 3
  | .sequence => 3
  | .publish => 0

def headerCharge (l : Layout) : HeaderPoint → Nat
  | .iv => 118
  | .protocol => 48
  | .version => 4
  | .nonce => 90
  | .width => 5
  | .identity => 2
  | .sender => 229
  | .afterSender => 2
  | .authWidths => 4
  | .signature => 454
  | .ephemeral => 236
  | .record => 5 + (7 * l.recordCount.toNat + 2)
  | .skip => 1
  | .idNonce => 117
  | .sequence => 54
  | .publish => 0

variable {t u v : Machine} {ps : List HeaderPoint} {es ds : List BlockTrace}

theorem HeaderBlock.local_length {j e}
    (run : HeaderBlock linked p base stop l f i a text j s e t) :
    e.localOps.length = headerLocal j := by
  cases run.plan with
  | field edge tr => cases edge <;> rfl
  | _ => rfl

theorem HeaderBlock.charge {j e}
    (run : HeaderBlock linked p base stop l f i a text j s e t) :
    e.steps = headerCharge l j := by
  rw [run.replay.steps,run.local_length,run.child_key]
  cases j <;> rfl

theorem header_steps
    (run : HeaderRun (HeaderBlock linked p base stop l f i a text) ps s es t) :
    (es.map BlockTrace.steps).sum = (ps.map (headerCharge l)).sum := by
  induction run with
  | done => rfl
  | step first _ ih =>
    simp only [List.map_cons,List.sum_cons,first.charge,ih]

theorem header_bound (record : i.flag = 2 → l.recordUsed i) :
    ((headerOrder i.flag).map (headerCharge l)).sum ≤ 3600 := by
  unfold headerOrder
  split
  · simp [headerCharge]
  split
  · rename_i two
    have small := (record two).2
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,headerCharge]
    omega
  · simp [headerCharge]

theorem header_children {i' : Input} {a' : Authdata}
    (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (left : HeaderRun (HeaderBlock linked p base stop l f i a text) ps s es t)
    (right : HeaderRun (HeaderBlock linked p base stop l f i' a' text) ps u ds v) :
    es.map BlockTrace.children = ds.map BlockTrace.children := by
  induction left generalizing u ds v with
  | done => cases right; rfl
  | step h _ ih =>
    cases right with
    | step k rest =>
      have key := (h.child_key).trans (k.child_key).symm
      exact congrArg₂ List.cons (BlockReplay.public_child copy store h.replay k.replay key) (ih rest)

end Discv5.PacketEncode.RISCV64
