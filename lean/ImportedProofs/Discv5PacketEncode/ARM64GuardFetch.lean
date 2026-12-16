import ImportedProofs.Discv5PacketEncode.ARM64HeaderFetch
import ImportedProofs.Discv5PacketEncode.ARM64CheckCost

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


variable {u : State} {flag len n message cap : Address}

theorem auth_fetches (n : Address)
    (place : s.pc = u.pc)
    (left : s.readReg64 (.gpr 24) = flag) (right : u.readReg64 (.gpr 24) = flag)
    : fetches (authTrace base s n) = fetches (authTrace base u n) := by
  simp only [authTrace,flagTrace,handshakeTrace,flagState,left,right]
  cases s; cases u; dsimp only at place; cases place
  repeat' first | rfl | split

private theorem header_pair (pc : s.pc = u.pc) :
    fetches (headerTrace s) = fetches (headerTrace u) := by
  cases s; cases u; dsimp only at pc; cases pc; rfl

private theorem total_pair (pc : s.pc = u.pc) (left : s.readReg64 (.gpr 24) = flag)
    (right : u.readReg64 (.gpr 24) = flag) (message : Address) :
    fetches (totalTrace s message) = fetches (totalTrace u message) ∧
    (totalState s message).pc = (totalState u message).pc := by
  simp only [totalTrace,totalState,left,right]
  cases s; cases u; dsimp only at pc; cases pc
  split <;> exact ⟨rfl,rfl⟩

private theorem limit_pair (pc : s.pc = u.pc) :
    fetches (limitTrace s) = fetches (limitTrace u) := by
  cases s; cases u; dsimp only at pc; cases pc; rfl

private theorem capacity_pair (pc : s.pc = u.pc) (cap : Address) :
    fetches (capacityTrace base s cap) = fetches (capacityTrace base u cap) := by
  cases s; cases u; dsimp only at pc; cases pc
  unfold capacityTrace
  split <;> rfl

theorem sizing_fetches (message cap : Address)
    (place : s.pc = u.pc)
    (left : s.readReg64 (.gpr 24) = flag) (right : u.readReg64 (.gpr 24) = flag)
    (first : s.readReg64 (.gpr 9) = len) (second : u.readReg64 (.gpr 9) = len)
    : fetches (sizingTrace base s message cap) =
      fetches (sizingTrace base u message cap) := by
  have hpc : (headerState base s).pc = (headerState base u).pc := by
    simp only [headerState,left,right]
    rfl
  obtain ⟨mid,last⟩ := total_pair hpc ((header_result base s).2.2.1.trans left)
    ((header_result base u).2.2.1.trans right) message
  have lim : (limitState base (totalState (headerState base s) message)).pc =
      (limitState base (totalState (headerState base u) message)).pc := by
    simp only [limitState,(total_result (headerState base s) message).1,
      (total_result (headerState base u) message).1,
      (header_result base s).2.2.1,(header_result base u).2.2.1,
      (header_result base s).2.1,(header_result base u).2.1,
      headerSize,first,second,left,right]
    rfl
  simp only [sizingTrace,bytesNeeded,headerSize,first,second,left,right]
  split <;> rw [fetches_append,fetches_append] <;>
    simp only [fetches_append,header_pair place,mid,limit_pair last,capacity_pair lim]

end Discv5.PacketEncode.ARM64
