import ImportedProofs.Discv5PacketEncode.RISCV64SupplyData
import ImportedProofs.Discv5PacketEncode.RISCV64SealChoice
import ImportedProofs.Discv5PacketEncode.StackTouch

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

open Discv5.Bucket.RISCV64 (word_regs)

def decisionData (f : Discv5.PacketEncode.Frame) (flag : UInt64) : List Touch :=
  if flag = 1 then []
  else [.data true (f.workingSP + 1168#64) 8,
      .data true (f.workingSP + 1152#64) 8,
      .data true (f.workingSP + 1160#64) 8]

theorem DecisionRun.data {ops} {t : Machine}
    (run : DecisionRun linked p base stop l f i a s ops t) :
    localData ops = decisionData f i.flag := by
  rw [run.trace]
  by_cases who : i.flag = 1
  · simp only [decisionData,decisionOps,choiceOps,if_pos who]
    rfl
  · simp only [decisionData,decisionOps,choiceOps,if_neg who]
    let u := tailSlotState linked s base (Segment.sealedBody.dst l f i a)
    let next : SiteIndex := if i.flag.toBitVec = 1#64 then 156 else 139
    let v := branchState (advanceData u (base+428#64) .x17 1#64) (sitePC linked base next)
    change [atBase true ((cipherList1 linked v base f.workingSP).regs.get? .x6) 16#64 8,
      atBase true ((cipherList3 linked p v base f.workingSP).regs.get? .x6) 0#64 8,
      atBase true ((cipherList5 linked p v base f.workingSP).regs.get? .x6) 8#64 8] = _
    simp [cipherList5,cipherList4,cipherList3,cipherList2,cipherList1,storedWord,word_regs,
      advanceData,read_put_other,read_put,atBase,BitVec.add_assoc]

theorem decision_safe (w : Workspace l f i text) (arch : f.isa = .riscv64) (flag : UInt64) :
    Touch.Covered l f text (decisionData f flag) := by
  unfold decisionData
  split
  · exact .nil
  · exact .cons (.work (off := 1168) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 1152) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 1160) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      .nil))

theorem supply_safe (w : Workspace l f i text) (arch : f.isa = .riscv64)
    (sizes : Buffers l i a) (j : Supply) : Touch.Covered l f text (supplyData l f j) := by
  have room := sizes.prefix_room.1
  cases j with
  | plain =>
    exact .cons (.header (n := 8) (off := 544) w (by decide))
      (.cons (.header (n := 8) (off := 528) w (by decide))
      (.cons (.header (n := 8) (off := 536) w (by decide))
      (.cons (.work (off := 128) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 112) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 120) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 648) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 632) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      (.cons (.work (off := 640) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      .nil))))))))
  | iv =>
    exact .cons (.packet (n := 8) (off := 8) w (by omega))
      (.cons (.packet (n := 8) (off := 16) w (by omega))
      .nil)
  | masked =>
    exact .nil
  | sealedBody =>
    exact .cons (.work (off := 1168) w (by rw [Frame.privateSize,arch]; decide) (by decide))
      .nil

end Discv5.PacketEncode.RISCV64
