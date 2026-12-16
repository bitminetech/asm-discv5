import ImportedProofs.Discv5PacketEncode.X86_64Platform
import ImportedProofs.Discv5PacketEncode.X86_64Checked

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


private theorem auth_fixed (n : Address) : fixedRegs (authState base s n) = fixedRegs s := by
  simp only [authState,handshakeState,flagState]
  repeat' first | rfl | split

private theorem cap_fixed (cap : Address) :
    fixedRegs (capacityState base s cap) = fixedRegs s := by
  unfold capacityState
  repeat' first | rfl | split

private theorem limit_fixed : fixedRegs (limitState base s) = fixedRegs s := by
  rfl

private theorem total_fixed (message : Address) :
    fixedRegs (totalState s message) = fixedRegs s := by
  unfold totalState
  split <;> rfl

private theorem size_fixed (message cap : Address) :
    fixedRegs (sizingState base s message cap) = fixedRegs s := by
  unfold sizingState
  split
  · rw [limit_fixed,total_fixed]; rfl
  · rw [cap_fixed,limit_fixed,total_fixed]; rfl

private theorem before_fixed (base : Val) (s : Cpu) (n message cap : Val) :
    fixedRegs (preflightState base s n message cap) = fixedRegs s := by
  unfold preflightState
  split
  · exact auth_fixed _
  · rw [size_fixed,auth_fixed]

private theorem inputs_fixed (flag : Val) : fixedRegs (inputs s flag) = fixedRegs s := by rfl
private theorem saved_fixed : fixedRegs (frameState s) = fixedRegs s := by rfl

theorem checked_fixed : fixedRegs (checkedState l s i) = fixedRegs s := by
  rw [checkedState,before_fixed,initialArgs,inputs_fixed,saved_fixed]

end Discv5.PacketEncode.X86_64
