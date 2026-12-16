import ImportedProofs.Discv5PacketEncode.ARM64Checked

namespace Discv5.PacketEncode.ARM64
open Arm64
open Discv5.Bucket.ARM64 (pushed continuation slot stack)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : State} {targets : Children} {calls : CallWords}

open Discv5.Baseline
variable {p : Children} {base : Address}

def authCharge (flag n : Address) : Nat :=
  (if flag = 0#64 then 2 else if flag = 1#64 then 5 else 7) +
  (if flag = 2#64 then (if 300#64 < n then 3 else 4) else 0)

def sizingCharge (flag len message cap : Address) : Nat :=
  7 + (if flag = 1#64 then 0 else 3) +
    (if 1280#64 < wireTotal flag (len+39#64) message then 0 else
      if cap < 24#64 then 4 else 6)

def checkCharge (flag n message cap : Address) : Nat :=
  16 + (authCharge flag n +
    match authWord flag n with
    | none => 0
    | some len => sizingCharge flag len message cap)

theorem check_bound (flag n message cap : Address) : checkCharge flag n message cap ≤ 43 := by
  have small : authCharge flag n ≤ 11 := by
    unfold authCharge
    repeat' first | decide | split
  have bound (len : Address) : sizingCharge flag len message cap ≤ 16 := by
    unfold sizingCharge
    repeat' first | decide | split
  unfold checkCharge
  cases authWord flag n with
  | none => dsimp only; omega
  | some len => have := bound len; dsimp only; omega

private theorem auth_steps (n : Address) :
    (authTrace base s n).length = authCharge (s.readReg64 (.gpr 24)) n := by
  simp only [authTrace,flagTrace,handshakeTrace,authCharge]
  repeat' first | rfl | split

private theorem sizing_steps (len message cap : Address)
    (size : s.readReg64 (.gpr 9) = len) :
    (sizingTrace base s message cap).length =
      sizingCharge (s.readReg64 (.gpr 24)) len message cap := by
  simp only [sizingTrace,totalTrace,capacityTrace,sizingCharge,bytesNeeded,headerSize,
    (header_result base s).2.2.1,size]
  repeat' first | rfl | split

private theorem preflight_steps (n message cap : Address)
    (initial : s.readReg64 (.gpr 9) = 32#64) :
    16 + (preflightTrace base s n message cap).length =
      checkCharge (s.readReg64 (.gpr 24)) n message cap := by
  cases h : authWord (s.readReg64 (.gpr 24)) n with
  | none => simp only [preflightTrace,checkCharge,h,auth_steps,Nat.add_zero]
  | some len =>
    have size := auth_value base s n initial h
    obtain ⟨_,_,_,_,_,_,_,_,code⟩ := auth_preserves base s n
    simp only [preflightTrace,checkCharge,h,List.length_append,auth_steps,
      sizing_steps len message cap size,code]

theorem check_steps :
    (checkTrace p l s i).length =
      checkCharge i.flag.toBitVec l.recordCount (BitVec.ofNat 64 i.message.size)
        (BitVec.ofNat 64 l.packet.bytes) := by
  rw [checkTrace,List.length_append]
  exact preflight_steps (s := initialArgs s i)
    (base := s.pc) l.recordCount
    (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes) rfl

end Discv5.PacketEncode.ARM64
