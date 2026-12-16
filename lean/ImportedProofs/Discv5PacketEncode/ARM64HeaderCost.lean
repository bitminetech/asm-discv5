import ImportedProofs.Discv5PacketEncode.ARM64HeaderKey

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


def headerLocal : HeaderPoint → Nat
  | .iv => 5
  | .protocol => 3
  | .version => 5
  | .nonce => 3
  | .width => 4
  | .identity => 2
  | .sender => 3
  | .afterSender => 2
  | .authWidths => 4
  | .signature => 3
  | .ephemeral => 3
  | .record => 5
  | .skip => 1
  | .idNonce => 3
  | .sequence => 3
  | .publish => 0

def headerCharge (l : Layout) : HeaderPoint → Nat
  | .iv => 21
  | .protocol => 37
  | .version => 5
  | .nonce => 33
  | .width => 4
  | .identity => 2
  | .sender => 31
  | .afterSender => 2
  | .authWidths => 4
  | .signature => 55
  | .ephemeral => 36
  | .record => 5 + (6 * (l.recordCount.toNat / 8) + 5 * (l.recordCount.toNat % 8) + 4)
  | .skip => 1
  | .idNonce => 19
  | .sequence => 46
  | .publish => 0

variable {t u v : State} {ps : List HeaderPoint} {es ds : List BlockTrace}

theorem HeaderBlock.local_length {j e}
    (run : HeaderBlock base p calls l f i a text j s e t) :
    e.localOps.length = headerLocal j := by
  cases run.plan with
  | field edge tr => cases edge <;> rfl
  | _ => rfl

theorem HeaderBlock.charge {j e}
    (rel : Relocations base p calls)
    (run : HeaderBlock base p calls l f i a text j s e t) :
    e.steps = headerCharge l j := by
  rw [run.replay.steps,run.local_length,run.child_key rel]
  cases j <;> rfl

theorem header_steps
    (rel : Relocations base p calls)
    (run : HeaderRun (HeaderBlock base p calls l f i a text) ps s es t) :
    (es.map BlockTrace.steps).sum = (ps.map (headerCharge l)).sum := by
  induction run with
  | done => rfl
  | step first _ ih =>
    simp only [List.map_cons,List.sum_cons,first.charge rel,ih]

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
    (copy : Equal Copy.ARM64.requirements)
    (store : Equal StoreBE.ARM64.requirements)
    (rel : Relocations base p calls)
    (left : HeaderRun (HeaderBlock base p calls l f i a text) ps s es t)
    (right : HeaderRun (HeaderBlock base p calls l f i' a' text) ps u ds v) :
    es.map BlockTrace.children = ds.map BlockTrace.children := by
  induction left generalizing u ds v with
  | done => cases right; rfl
  | step h _ ih =>
    cases right with
    | step k rest =>
      have key := (h.child_key rel).trans (k.child_key rel).symm
      exact congrArg₂ List.cons (BlockReplay.public_child copy store h.replay k.replay key) (ih rest)

end Discv5.PacketEncode.ARM64
