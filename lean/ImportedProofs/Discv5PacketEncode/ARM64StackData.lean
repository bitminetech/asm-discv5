import ImportedProofs.Discv5PacketEncode.ARM64Contract
import ImportedProofs.Discv5PacketEncode.ARM64HeaderGuard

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


def spillOperands (f : Discv5.PacketEncode.Frame) : List Touch :=
  [.data true (f.low + 3888#64) 8,
    .data true (f.low + 3896#64) 8,
    .data true (f.low + 3904#64) 8,
    .data true (f.low + 3912#64) 8,
    .data true (f.low + 3920#64) 8,
    .data true (f.low + 3928#64) 8,
    .data true (f.low + 3936#64) 8,
    .data true (f.low + 3944#64) 8,
    .data true (f.low + 3952#64) 8,
    .data true (f.low + 3960#64) 8,
    .data true (f.low + 3968#64) 8,
    .data true (f.low + 3976#64) 8]

def returnOperands (f : Discv5.PacketEncode.Frame) : List Touch :=
  [.data false (f.low + 3968#64) 8,
    .data false (f.low + 3976#64) 8,
    .data false (f.low + 3952#64) 8,
    .data false (f.low + 3960#64) 8,
    .data false (f.low + 3936#64) 8,
    .data false (f.low + 3944#64) 8,
    .data false (f.low + 3920#64) 8,
    .data false (f.low + 3928#64) 8,
    .data false (f.low + 3904#64) 8,
    .data false (f.low + 3912#64) 8,
    .data false (f.low + 3888#64) 8,
    .data false (f.low + 3896#64) 8]

theorem spill_data (entry : Entry p calls l f i text s) :
    localData (setupTrace s p) = spillOperands f := by
  change [Touch.data true (s.sp + (-96#64)) 8,
      Touch.data true (s.sp + (-96#64) + 8#64) 8,
      Touch.data true (s.sp - 96#64 + 16#64) 8,
      Touch.data true (s.sp - 96#64 + 16#64 + 8#64) 8,
      Touch.data true (s.sp - 96#64 + 32#64) 8,
      Touch.data true (s.sp - 96#64 + 32#64 + 8#64) 8,
      Touch.data true (s.sp - 96#64 + 48#64) 8,
      Touch.data true (s.sp - 96#64 + 48#64 + 8#64) 8,
      Touch.data true (s.sp - 96#64 + 64#64) 8,
      Touch.data true (s.sp - 96#64 + 64#64 + 8#64) 8,
      Touch.data true (s.sp - 96#64 + 80#64) 8,
      Touch.data true (s.sp - 96#64 + 80#64 + 8#64) 8] = _
  simp only [spillOperands,Frame.low,Frame.depth,entry.arch,entry.ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem restore_data (p : Children) (s t : State)
    (sp : t.sp = f.workingSP) (arch : f.isa = .arm64) :
    localData (finishTrace s t p) = returnOperands f := by
  change [Touch.data false (t.sp + 2352#64 + 80#64) 8,
      Touch.data false (t.sp + 2352#64 + 80#64 + 8#64) 8,
      Touch.data false (t.sp + 2352#64 + 64#64) 8,
      Touch.data false (t.sp + 2352#64 + 64#64 + 8#64) 8,
      Touch.data false (t.sp + 2352#64 + 48#64) 8,
      Touch.data false (t.sp + 2352#64 + 48#64 + 8#64) 8,
      Touch.data false (t.sp + 2352#64 + 32#64) 8,
      Touch.data false (t.sp + 2352#64 + 32#64 + 8#64) 8,
      Touch.data false (t.sp + 2352#64 + 16#64) 8,
      Touch.data false (t.sp + 2352#64 + 16#64 + 8#64) 8,
      Touch.data false (t.sp + 2352#64) 8,
      Touch.data false (t.sp + 2352#64 + 8#64) 8] = _
  simp only [returnOperands,Frame.low,Frame.depth,sp,Frame.workingSP,Frame.privateSize,arch,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end Discv5.PacketEncode.ARM64
