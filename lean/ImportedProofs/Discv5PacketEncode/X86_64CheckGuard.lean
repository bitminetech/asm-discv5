import ImportedProofs.Discv5PacketEncode.X86_64CheckData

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


private theorem sizing_safe (w : Workspace l f i text) (arch : f.isa = .x86_64)
    (flag len message : Address) :
    Touch.Covered l f text (sizingOperands l f flag len message) := by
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
  · exact .append (.cons (.work (off := 2344) w (by rw [Frame.privateSize,arch]; decide) (by decide)) .nil) (read.append (.cons (.work (off := 2352) w (by rw [Frame.privateSize,arch]; decide) (by decide)) .nil))
  · exact .append (.append (.cons (.work (off := 2344) w (by rw [Frame.privateSize,arch]; decide) (by decide)) .nil) (read.append (.cons (.work (off := 2352) w (by rw [Frame.privateSize,arch]; decide) (by decide)) .nil))) capacity

theorem check_safe (w : Workspace l f i text) (arch : f.isa = .x86_64) :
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
  | some len => exact count.append (sizing_safe w arch _ len _)

theorem check_paired {i' : Input} {u : Cpu}
    (entry : Entry p calls g auth l f i text s)
    (entry' : Entry p calls g auth l f i' text u)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size) :
    localData (checkTrace l s i) = localData (checkTrace l u i') := by
  rw [check_data entry,check_data entry',checkOperands,checkOperands,flag,message]

end Discv5.PacketEncode.X86_64
