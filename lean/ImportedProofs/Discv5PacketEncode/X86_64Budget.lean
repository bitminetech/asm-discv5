import ImportedProofs.Discv5PacketEncode.X86_64WireCost
import ImportedProofs.Discv5PacketEncode.X86_64CheckCost
import ImportedProofs.Discv5PacketEncode.X86_64HeaderCost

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

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


def History.steps (initial : Nat) : History → Nat
  | .failed ops => initial + ops.length
  | .written tr => initial + (tr.clear.map BlockTrace.steps).sum +
      tr.plain.steps + tr.wire.steps + tr.exit.length

noncomputable def instructionBound (i : Input) : Nat :=
  40000 + match prepare i with
    | .ok a => maskBound i a + sealBound i a
    | .error _ => 0

theorem rejection_steps : (rejectionOps s (checkedState l s i) (l.statusChoice i)).length ≤ 18 := by
  unfold rejectionOps
  split
  · change (9 : Nat) ≤ 18; decide
  · change (8 : Nat) ≤ 18; decide

variable {peer : Peer (packetScope l f text)} {tick : Nat}

theorem Execution.bounded {tr} {out : Cpu}
    (entry : Entry p calls g auth l f i text s)
    (run : Execution p calls g auth l f i text peer tick s tr out) :
    tr.steps (checkTrace l s i).length ≤ instructionBound i := by
  rw [check_steps]
  have front : checkCharge i.flag.toBitVec l.recordCount (BitVec.ofNat 64 i.message.size)
        (BitVec.ofNat 64 l.packet.bytes) ≤ 48 :=
    Nat.le_trans (check_bound _ _ _ _) (by decide)
  cases tr with
  | failed ops =>
    obtain ⟨_,failed,_⟩ := run
    rw [History.steps,failed]
    have limit : (rejectionOps s (checkedState l s i) (l.statusChoice i)).length ≤ 18 := rejection_steps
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
    rw [History.steps,header_steps entry.entry.relocations header,exit.steps,instructionBound,ok]
    change _ ≤ 40000 + (maskBound i a + sealBound i a)
    omega

end Discv5.PacketEncode.X86_64
