import ImportedProofs.Discv5PacketEncode.ARM64StackData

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

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


def sizingOperands (l : Layout) (flag len message : Address) : List Touch :=
  let first : List Touch := [] ++
    ((if flag = 1#64 then [] else [.data false (l.message.base + 16#64) 8]) ++
      [])
  if 1280#64 < wireTotal flag (len+39#64) message then first
  else first ++ [.data false (l.packet.base + 0#64) 8]

def guardOperands (l : Layout) (flag message : Address) : List Touch :=
  let first := if flag = 2#64 then [Touch.data false (l.head + 216#64) 8] else []
  match authWord flag l.recordCount with
  | none => first
  | some len => first ++ sizingOperands l flag len message

private theorem flag_data :
    localData (flagTrace base s) = [] := by
  unfold flagTrace
  repeat' first | rfl | split

private theorem handshake_data {n : Address}
    (head : s.readReg64 (.gpr 19) = l.head) :
    localData (handshakeTrace base s n) =
      [.data false (l.head + 216#64) 8] := by
  unfold handshakeTrace
  split
  all_goals
    change [Touch.data false (s.readReg64 (.gpr 19) + 216#64) 8] = _
    rw [head]

theorem auth_data (head : s.readReg64 (.gpr 19) = l.head) :
    localData (authTrace base s l.recordCount) =
      if (s.readReg64 (.gpr 24)) = 2#64 then [.data false (l.head + 216#64) 8] else [] := by
  simp only [authTrace]
  split
  · rw [localData_append,flag_data,List.nil_append]
    apply handshake_data ((flag_result base s).2.2.1.trans head)
  · exact flag_data

theorem capacity_data {cap : Address} (out : s.readReg64 (.gpr 23) = l.packet.base) :
    localData (capacityTrace base s cap) = [.data false (l.packet.base + 0#64) 8] := by
  unfold capacityTrace
  split
  all_goals
    change [Touch.data false (s.readReg64 (.gpr 23) + 0#64) 8] = _
    rw [out]

theorem total_data {message : Address}
    (msg : s.readReg64 (.gpr 22) = l.message.base) :
    localData (totalTrace s message) =
      if (s.readReg64 (.gpr 24)) = 1#64 then [] else [.data false (l.message.base + 16#64) 8] := by
  unfold totalTrace
  split
  · rfl
  · change [Touch.data false (s.readReg64 (.gpr 22) + 16#64) 8] = _
    rw [msg]

end Discv5.PacketEncode.ARM64
