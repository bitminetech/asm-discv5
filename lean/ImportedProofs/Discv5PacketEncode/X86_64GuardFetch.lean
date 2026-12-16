import ImportedProofs.Discv5PacketEncode.X86_64HeaderFetch
import ImportedProofs.Discv5PacketEncode.X86_64CheckCost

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


variable {u : Cpu} {flag len n message cap : Address}

theorem auth_fetches (n : Address)
    (place : s.rip = u.rip)
    (left : s.regs.r15 = flag) (right : u.regs.r15 = flag)
    : fetches (authTrace base s n) = fetches (authTrace base u n) := by
  simp only [authTrace,flagTrace,handshakeTrace,flagState,left,right]
  cases s; cases u; dsimp only at place; cases place
  repeat' first | rfl | split

theorem sizing_fetches (message cap : Address)
    (place : s.rip = u.rip)
    (left : s.regs.r15 = flag) (right : u.regs.r15 = flag)
    (first : s.regs.rcx = len) (second : u.regs.rcx = len)
    : fetches (sizingTrace base s message cap) =
      fetches (sizingTrace base u message cap) := by
  simp only [sizingTrace,capacityTrace,totalTrace,limitState,
    (total_result (headerState base s) message).1,
    (total_result (headerState base u) message).1,
    (header_result base s).2.1,(header_result base u).2.1,(header_result base s).1,(header_result base u).1,
    bytesNeeded,headerSize,first,second,left,right]
  simp only [totalState,(header_result base s).2.1,(header_result base u).2.1,left,right]
  simp only [headerState,left,right]
  simp only [apply_ite fetches,fetches_append]
  simp only [fetches,headerTrace,limitTrace,compareTrace,List.map_append,List.map_cons,List.map_nil]
  cases s; cases u; dsimp only at place; cases place
  repeat' first | rfl | split

end Discv5.PacketEncode.X86_64
