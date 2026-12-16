import ImportedProofs.Discv5PacketEncode.ARM64SupplyData
import ImportedProofs.Discv5PacketEncode.ARM64SealChoice
import ImportedProofs.Discv5PacketEncode.StackTouch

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


def decisionData (f : Discv5.PacketEncode.Frame) (flag : UInt64) : List Touch :=
  if flag = 1 then []
  else [.data true (f.workingSP + 1056#64) 8,
      .data true (f.workingSP + 1040#64) 8,
      .data true (f.workingSP + 1048#64) 8]

theorem DecisionRun.data {ops} {t : State}
    (run : DecisionRun base p calls l f i a s ops t) :
    localData ops = decisionData f i.flag := by
  rw [run.trace]
  by_cases who : i.flag = 1
  · simp only [decisionData,decisionOps,choiceOps,if_pos who]
    rfl
  · simp only [decisionData,decisionOps,choiceOps,if_neg who]
    change [Touch.data true (s.sp + 1040#64 + 16#64) 8,
      Touch.data true (s.sp + 1040#64 + 0#64) 8,
      Touch.data true (s.sp + 1040#64 + 8#64) 8] = _
    simp [run.stack,BitVec.add_assoc]

theorem decision_safe (w : Workspace l f i text) (arch : f.isa = .arm64) (flag : UInt64) :
    Touch.Covered l f text (decisionData f flag) := by
  unfold decisionData
  split
  · exact .nil
  · exact .cons (.work (off := 1056) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 1040) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 1048) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      .nil))

theorem supply_safe (w : Workspace l f i text) (arch : f.isa = .arm64)
    (sizes : Buffers l i a) (j : Supply) : Touch.Covered l f text (supplyData l f j) := by
  have room := sizes.prefix_room.1
  cases j with
  | plain =>
    exact .cons (.header (n := 8) (off := 544) w (by decide))
      (.cons (.header (n := 8) (off := 528) w (by decide))
      (.cons (.header (n := 8) (off := 536) w (by decide))
      (.cons (.work (off := 16) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 0) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 8) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 536) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 520) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 528) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      .nil))))))))
  | iv =>
    exact .cons (.packet (n := 8) (off := 8) w (by omega))
      (.cons (.packet (n := 8) (off := 16) w (by omega))
      .nil)
  | masked =>
    exact .nil
  | sealedBody =>
    exact .cons (.work (off := 1056) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      .nil

end Discv5.PacketEncode.ARM64
