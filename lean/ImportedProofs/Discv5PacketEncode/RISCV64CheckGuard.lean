import ImportedProofs.Discv5PacketEncode.RISCV64CheckData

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


private theorem sizing_safe (w : Workspace l f i text)
    (flag len message : Address) :
    Touch.Covered l f text (sizingOperands l flag len message) := by
  have room : 16 + 8 ≤ l.message.bytes := by
    have valid := w.valid.messageLayout
    unfold Layout.messageList Crypto.Reference.ByteList.WellFormed at valid
    dsimp only at valid
    omega
  have read : Touch.Covered l f text
      (if flag = 1#64 then [] else [.data false (l.message.base + 16#64) 8]) := by
    split
    · exact .nil
    · exact .cons (.message (off := 16) (n := 8) w room) .nil
  have capacity : Touch.Covered l f text [.data false (l.packet.base + 0#64) 8] :=
    .cons (.packet (off := 0) (n := 8) w w.valid.packetRoom) .nil
  unfold sizingOperands
  dsimp only
  split
  · exact .append (.nil) (read.append (.nil))
  · exact .append (.append (.nil) (read.append (.nil))) capacity

theorem check_safe (w : Workspace l f i text) (arch : f.isa = .riscv64) :
    Touch.Covered l f text (checkOperands l f i) := by
  have count : Touch.Covered l f text
      (if i.flag.toBitVec = 2#64 then [.data false (l.head + 216#64) 8] else []) := by
    split
    · exact .cons (.header (off := 216) (n := 8) w (by decide)) .nil
    · exact .nil
  unfold checkOperands
  refine .append ((spill_safe w arch).append
    (.cons (.header (off := 32) (n := 8) w (by decide)) .nil)) ?_
  unfold guardOperands
  cases authWord i.flag.toBitVec l.recordCount with
  | none => exact count
  | some len => exact count.append (sizing_safe w _ len _)

theorem check_paired {i' : Input} {u : Machine}
    (entry : Entry linked p base l f i text s)
    (entry' : Entry linked p base l f i' text u)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size) :
    localData (checkTrace linked p base l s i) = localData (checkTrace linked p base l u i') := by
  rw [check_data entry,check_data entry',checkOperands,checkOperands,flag,message]

end Discv5.PacketEncode.RISCV64
