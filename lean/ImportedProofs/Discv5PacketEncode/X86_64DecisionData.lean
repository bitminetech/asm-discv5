import ImportedProofs.Discv5PacketEncode.X86_64SupplyData
import ImportedProofs.Discv5PacketEncode.X86_64SealChoice
import ImportedProofs.Discv5PacketEncode.StackTouch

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


def decisionData (f : Discv5.PacketEncode.Frame) (flag : UInt64) : List Touch :=
  if flag = 1 then [.data true (f.workingSP + 2360#64) 8]
  else [.data true (f.workingSP + 2360#64) 8,
      .data true (f.workingSP + 1056#64) 8,
      .data true (f.workingSP + 1040#64) 8,
      .data true (f.workingSP + 1048#64) 8]

theorem DecisionRun.data {ops} {t : Cpu}
    (run : DecisionRun base p calls g l f i a s ops t) :
    localData ops = decisionData f i.flag := by
  rw [run.trace]
  by_cases who : i.flag = 1
  · simp only [decisionData,decisionOps,choiceOps,if_pos who]
    change [Touch.data true (s.regs.rsp + 0#64 + 2360#64) 8] = _
    simp [run.stack]
  · simp only [decisionData,decisionOps,choiceOps,if_neg who]
    change [Touch.data true (s.regs.rsp + 0#64 + 2360#64) 8,
      Touch.data true (s.regs.rsp + 1040#64 + 0#64 + 16#64) 8,
      Touch.data true (s.regs.rsp + 1040#64 + 0#64 + 0#64) 8,
      Touch.data true (s.regs.rsp + 1040#64 + 0#64 + 8#64) 8] = _
    simp [run.stack,BitVec.add_assoc]

theorem decision_safe (w : Workspace l f i text) (arch : f.isa = .x86_64) (flag : UInt64) :
    Touch.Covered l f text (decisionData f flag) := by
  unfold decisionData
  split
  · exact .cons (.work (off := 2360) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      .nil
  · exact .cons (.work (off := 2360) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 1056) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 1040) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 1048) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      .nil)))

theorem supply_safe (w : Workspace l f i text) (arch : f.isa = .x86_64)
    (sizes : Buffers l i a) (j : Supply) : Touch.Covered l f text (supplyData l f j) := by
  have room := sizes.prefix_room.1
  cases j with
  | plain =>
    exact .cons (.work (off := 2344) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.header (n := 8) (off := 544) w (by decide))
      (.cons (.header (n := 8) (off := 528) w (by decide))
      (.cons (.header (n := 8) (off := 536) w (by decide))
      (.cons (.work (off := 16) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 0) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 8) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 536) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 520) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 528) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.calleeLink w arch)
      .nil))))))))))
  | iv =>
    exact .cons (.packet (n := 8) (off := 8) w (by omega))
      (.cons (.work (off := 2352) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.packet (n := 8) (off := 16) w (by omega))
      (.cons (.calleeLink w arch)
      .nil)))
  | masked =>
    exact .cons (.work (off := 2344) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.calleeLink w arch)
      .nil)
  | sealedBody =>
    exact .cons (.work (off := 2360) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 1056) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.calleeLink w arch)
      .nil))

end Discv5.PacketEncode.X86_64
