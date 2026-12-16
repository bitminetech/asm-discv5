import ImportedProofs.Discv5PacketEncode.RISCV64Checked

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Stable view savedGpr)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Machine} {linked : LinkedImage} {base : Address} {p : Placement}


def authCharge (flag n : Address) : Nat :=
  (if flag = 0#64 then 1 else if flag = 1#64 then 4 else 6) +
  (if flag = 2#64 then (if 300#64 < n then 3 else 4) else 0)

def sizingCharge (flag len message cap : Address) : Nat :=
  6 + (if flag = 1#64 then 0 else 3) +
    (if 1280#64 < wireTotal flag (len+39#64) message then 0 else
      if cap < 24#64 then 4 else 6)

def checkCharge (flag n message cap : Address) : Nat :=
  23 + (authCharge flag n +
    match authWord flag n with
    | none => 0
    | some len => sizingCharge flag len message cap)

theorem check_bound (flag n message cap : Address) : checkCharge flag n message cap ≤ 48 := by
  have small : authCharge flag n ≤ 10 := by
    unfold authCharge
    repeat' first | decide | split
  have bound (len : Address) : sizingCharge flag len message cap ≤ 15 := by
    unfold sizingCharge
    repeat' first | decide | split
  unfold checkCharge
  cases authWord flag n with
  | none => dsimp only; omega
  | some len => have := bound len; dsimp only; omega

private theorem auth_steps (flag n : Address) :
    (authTrace linked base s flag n).length = authCharge flag n := by
  simp only [authTrace,flagTrace,handshakeTrace,authCharge]
  repeat' first | rfl | split

private theorem sizing_steps (flag len message cap : Address) :
    (sizingTrace linked base s flag len message cap).length =
      sizingCharge flag len message cap := by
  simp only [sizingTrace,totalTrace,capacityTrace,sizingCharge,bytesNeeded]
  repeat' first | rfl | split

private theorem preflight_steps (flag n message cap : Address) :
    23 + (preflightTrace linked base s flag n message cap).length =
      checkCharge flag n message cap := by
  cases h : authWord flag n with
  | none => simp only [preflightTrace,checkCharge,h,auth_steps,Nat.add_zero]
  | some len =>
    simp only [preflightTrace,checkCharge,h,List.length_append,auth_steps,sizing_steps]

theorem check_steps :
    (checkTrace linked p base l s i).length =
      checkCharge i.flag.toBitVec l.recordCount (BitVec.ofNat 64 i.message.size)
        (BitVec.ofNat 64 l.packet.bytes) := by
  rw [checkTrace,List.length_append]
  exact preflight_steps (s := initialArgs p base l s i)
    (base := base) (linked := linked) i.flag.toBitVec l.recordCount
    (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)

end Discv5.PacketEncode.RISCV64
