import ImportedProofs.Discv5PacketEncode.RISCV64WireCost
import ImportedProofs.Discv5PacketEncode.RISCV64CheckCost
import ImportedProofs.Discv5PacketEncode.RISCV64HeaderCost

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


def History.steps (initial : Nat) : History → Nat
  | .failed ops => initial + ops.length
  | .written tr => initial + (tr.clear.map BlockTrace.steps).sum +
      tr.plain.steps + tr.wire.steps + tr.exit.length

noncomputable def instructionBound (i : Input) : Nat :=
  40000 + match prepare i with
    | .ok a => maskBound + sealBound i a
    | .error _ => 0

theorem rejection_steps : (rejectionOps linked base s (checkedState linked p base l s i) (l.statusChoice i)).length ≤ 18 := by
  unfold rejectionOps
  split
  · change (18 : Nat) ≤ 18; decide
  · change (17 : Nat) ≤ 18; decide

variable {peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick : Nat}

theorem Execution.bounded {tr} {out : Machine}
    (entry : Entry linked p base l f i text s)
    (run : Execution linked p base l f i text peer tick s tr out) :
    tr.steps (checkTrace linked p base l s i).length ≤ instructionBound i := by
  rw [check_steps]
  have front : checkCharge i.flag.toBitVec l.recordCount (BitVec.ofNat 64 i.message.size)
        (BitVec.ofNat 64 l.packet.bytes) ≤ 48 :=
    Nat.le_trans (check_bound _ _ _ _) (by decide)
  cases tr with
  | failed ops =>
    obtain ⟨_,failed,_⟩ := run
    rw [History.steps,failed]
    have limit : (rejectionOps linked base s (checkedState linked p base l s i) (l.statusChoice i)).length ≤ 18 := rejection_steps
    exact Nat.le_trans (Nat.add_le_add front limit)
      (Nat.le_trans (by decide : 48 + 18 ≤ 40000) (Nat.le_add_right _ _))
  | written tr =>
    obtain ⟨a,ok,choice,_,mid,u,target,header,plain,wire,exit⟩ := run
    have sizes := buffer_sizes entry.w.valid ok
    have correct := entry.w.valid.check
    rw [choice] at correct
    obtain ⟨_,_,_,_,_,_,_,record⟩ := correct
    have clearLimit := header_bound record
    have first := plain.bound sizes
    have last := wire.bound sizes
    rw [History.steps,header_steps header,exit.steps,instructionBound,ok]
    change _ ≤ 40000 + (maskBound + sealBound i a)
    omega

end Discv5.PacketEncode.RISCV64
