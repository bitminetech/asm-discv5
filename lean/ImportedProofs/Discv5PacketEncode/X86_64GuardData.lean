import ImportedProofs.Discv5PacketEncode.X86_64StackData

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


def sizingOperands (l : Layout) (f : Discv5.PacketEncode.Frame) (flag len message : Address) : List Touch :=
  let first : List Touch := [.data true (f.workingSP + 2344#64) 8] ++
    ((if flag = 1#64 then [] else [.data false (l.message.base + 16#64) 8]) ++
      [.data true (f.workingSP + 2352#64) 8])
  if 1280#64 < wireTotal flag (len+39#64) message then first
  else first ++ [.data false (l.packet.base + 0#64) 8]

def guardOperands (l : Layout) (f : Discv5.PacketEncode.Frame) (flag message : Address) : List Touch :=
  let first := if flag = 2#64 then [Touch.data false (l.head + 216#64) 8] else []
  match authWord flag l.recordCount with
  | none => first
  | some len => first ++ sizingOperands l f flag len message

private theorem flag_data :
    localData (flagTrace base s) = [] := by
  unfold flagTrace
  repeat' first | rfl | split

private theorem handshake_data {n : Address}
    (head : s.regs.rbx = l.head) :
    localData (handshakeTrace base s n) =
      [.data false (l.head + 216#64) 8] := by
  unfold handshakeTrace
  split
  all_goals
    change [Touch.data false (s.regs.rbx + 0#64 + 216#64) 8] = _
    rw [head,BitVec.add_zero]

theorem auth_data (head : s.regs.rbx = l.head) :
    localData (authTrace base s l.recordCount) =
      if (s.regs.r15) = 2#64 then [.data false (l.head + 216#64) 8] else [] := by
  simp only [authTrace]
  split
  · rw [localData_append,flag_data,List.nil_append]
    apply handshake_data ((flag_result base s).2.2.1.trans head)
  · exact flag_data

theorem capacity_data {cap : Address} (out : s.regs.r14 = l.packet.base) :
    localData (capacityTrace base s cap) = [.data false (l.packet.base + 0#64) 8] := by
  unfold capacityTrace
  split
  all_goals
    change [Touch.data false (s.regs.r14 + 0#64 + 0#64) 8] = _
    rw [out,BitVec.add_zero]

theorem total_data {message : Address}
    (msg : s.regs.r13 = l.message.base) :
    localData (totalTrace s message) =
      if (s.regs.r15) = 1#64 then [] else [.data false (l.message.base + 16#64) 8] := by
  unfold totalTrace
  split
  · rfl
  · change [Touch.data false (s.regs.r13 + 0#64 + 16#64) 8] = _
    rw [msg,BitVec.add_zero]

end Discv5.PacketEncode.X86_64
