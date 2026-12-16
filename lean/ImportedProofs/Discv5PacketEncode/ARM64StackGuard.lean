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


theorem entry_data (entry : Entry p calls l f i text s) :
    localData (entryTrace s p i.flag.toBitVec) = spillOperands f ++ [.data false (l.head + 32#64) 8] := by
  rw [entryTrace,localData_append,spill_data entry]
  apply congrArg (List.append (spillOperands f))
  change [Touch.data false (s.readReg64 .x0 + 32#64) 8] = _
  rw [entry.abi.1]

theorem SuccessExit.data {ops} {t out : State} (entry : Entry p calls l f i text s)
    (run : SuccessExit p calls f s t ops out) : localData ops = returnOperands f := by
  rw [run.trace]
  exact restore_data p s (success t) run.stack entry.arch

theorem rejection_data (entry : Entry p calls l f i text s) :
    localData (finishTrace s (checkedState l s i) p) = returnOperands f := by
  have sp := (checked_stack entry.w entry.arch entry.ptr entry.entry).1
  exact restore_data p s (checkedState l s i) sp entry.arch

theorem spill_safe (w : Workspace l f i text) (arch : f.isa = .arm64) :
    Touch.Covered l f text (spillOperands f) := by
  have fits (n : Nat) (h : n + 8 ≤ 3984) : n + 8 ≤ f.depth + f.linkSize := by
    rw [Frame.depth,Frame.linkSize,arch]
    exact h
  exact .cons (.stack (off := 3888) (n := 8) w (fits 3888 (by decide)))
    (.cons (.stack (off := 3896) (n := 8) w (fits 3896 (by decide)))
    (.cons (.stack (off := 3904) (n := 8) w (fits 3904 (by decide)))
    (.cons (.stack (off := 3912) (n := 8) w (fits 3912 (by decide)))
    (.cons (.stack (off := 3920) (n := 8) w (fits 3920 (by decide)))
    (.cons (.stack (off := 3928) (n := 8) w (fits 3928 (by decide)))
    (.cons (.stack (off := 3936) (n := 8) w (fits 3936 (by decide)))
    (.cons (.stack (off := 3944) (n := 8) w (fits 3944 (by decide)))
    (.cons (.stack (off := 3952) (n := 8) w (fits 3952 (by decide)))
    (.cons (.stack (off := 3960) (n := 8) w (fits 3960 (by decide)))
    (.cons (.stack (off := 3968) (n := 8) w (fits 3968 (by decide)))
    (.cons (.stack (off := 3976) (n := 8) w (fits 3976 (by decide)))
    .nil)))))))))))

theorem return_safe (w : Workspace l f i text) (arch : f.isa = .arm64) :
    Touch.Covered l f text (returnOperands f) := by
  have fits (n : Nat) (h : n + 8 ≤ 3984) : n + 8 ≤ f.depth + f.linkSize := by
    rw [Frame.depth,Frame.linkSize,arch]
    exact h
  exact .cons (.stack (off := 3968) (n := 8) w (fits 3968 (by decide)))
    (.cons (.stack (off := 3976) (n := 8) w (fits 3976 (by decide)))
    (.cons (.stack (off := 3952) (n := 8) w (fits 3952 (by decide)))
    (.cons (.stack (off := 3960) (n := 8) w (fits 3960 (by decide)))
    (.cons (.stack (off := 3936) (n := 8) w (fits 3936 (by decide)))
    (.cons (.stack (off := 3944) (n := 8) w (fits 3944 (by decide)))
    (.cons (.stack (off := 3920) (n := 8) w (fits 3920 (by decide)))
    (.cons (.stack (off := 3928) (n := 8) w (fits 3928 (by decide)))
    (.cons (.stack (off := 3904) (n := 8) w (fits 3904 (by decide)))
    (.cons (.stack (off := 3912) (n := 8) w (fits 3912 (by decide)))
    (.cons (.stack (off := 3888) (n := 8) w (fits 3888 (by decide)))
    (.cons (.stack (off := 3896) (n := 8) w (fits 3896 (by decide)))
    .nil)))))))))))

end Discv5.PacketEncode.ARM64
