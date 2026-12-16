import ImportedProofs.Discv5PacketEncode.ARM64Operands
import ImportedProofs.Discv5PacketEncode.ARM64BodyHost
import ImportedProofs.Discv5PacketEncode.BeforeBody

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

open Discv5.Bucket.ARM64 (stack pushed saved_length)

theorem checked_stack (w : Workspace l f i text)
    (arch : f.isa = .arm64) (ptr : f.sp = s.sp)
    (entry : SaveEntry p calls s) :
    let t := checkedState l s i
    t.sp = f.workingSP ∧ StackChanges l f text s.mem t.mem := by
  let t := checkedState l s i
  have inside (q : Address) (hit : (stack s).Contains q) : f.stack.Contains q := by
    apply w.stack.local_range (size := 96) (by rw [Frame.depth,arch]; decide)
    rw [ptr]
    exact hit
  obtain ⟨mem,sp⟩ := preflight_frame s.pc (initialArgs s i) l.recordCount
    (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)
  obtain ⟨_,work,stored,_⟩ := setup_cursor s
  obtain ⟨_,_,_,_,_,_,_,_,before,stable⟩ := input_abi (pushed s 6) i.flag.toBitVec
  have same : t.mem = spilled s := mem.trans (stable.trans stored)
  constructor
  · rw [Frame.workingSP,Frame.privateSize,arch,ptr]
    have h := sp.trans before
    rw [work] at h
    change t.sp = s.sp - 96#64 - 2352#64 at h
    rw [BitVec.sub_sub] at h
    exact h
  · intro q _ outside
    have dis : ¬(stack s).Contains q := fun hit => outside (inside q hit)
    have cells : t.mem.cells q = s.mem.cells q := by
      rw [same,spilled,privateSP]
      exact stack_prefix_outside entry (by rw [saved_length]) dis
    unfold Memory.read8
    rw [cells]

end Discv5.PacketEncode.ARM64
