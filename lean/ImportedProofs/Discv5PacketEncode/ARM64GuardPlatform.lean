import ImportedProofs.Discv5PacketEncode.ARM64Platform
import ImportedProofs.Discv5PacketEncode.ARM64Checked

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

theorem checked_fixed : fixedRegs (checkedState l s i) = fixedRegs s := by
  unfold checkedState preflightState
  split
  · rw [auth_fixed]; rfl
  · rw [size_fixed,auth_fixed]; rfl

end Discv5.PacketEncode.ARM64
