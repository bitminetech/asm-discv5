import ImportedProofs.Discv5PacketEncode.ClearPrefix
import ImportedProofs.Discv5PacketEncode.ARM64CopyFrame
import ImportedProofs.Discv5PacketEncode.ARM64SegmentRun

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

theorem clear_field {xs : List UInt8} (k : Field) (proof : Equal Copy.ARM64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (fieldSite k) s)
    (head : s.readReg64 (.gpr 19) = l.head) (out : s.readReg64 (.gpr 23) = l.packet.base)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (before : previous l s k) (use : k.active l i) (header : k ≠ .wireIV)
    (pos : 552 + xs.length = k.outputOffset) (prior : ClearPrefix s.mem l i xs)
    (rights : CopyRights base p (s) (nativeRegion l.inputArea) (nativeRegion (k.owner l))) :
    let q := setupField s k
    let u := copyStart base p (fieldTransfer k) q
    Path base calls s (fieldSetupTrace s k ++ [(q,.bl ((fieldTransfer k).disp base p))]) u ∧
    ∃ t trace, CopyEffect u t trace ∧
      Cursor base calls (fieldTransfer k).resume t ∧
      t.readReg64 .x0 = k.dst l + k.count ∧ t.sp = s.sp ∧
      ClearPrefix t.mem l i (xs ++ k.bytes i) := by
  have room := sizes.prefix_room.1
  rw [sizes.clearLen] at room
  have loan := Field.loan w.valid (by omega) k
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    field_copy proof k rel start head out before w.valid loan prior.args.toInputBytes use rights
  refine ⟨path,t,tr,effect,resume,endPtr,stack,prior.field w k header pos ?_ copied⟩
  obtain ⟨_,_,d,_,n,mem,saved⟩ := field_path k rel start head out before
  have fit : Region.Valid ⟨k.dst l,k.count.toNat⟩ := by rw [k.exact_count]; exact loan.dstValid
  have keep := copy_frame (l := l) (f := f) (text := text) effect d n fit
  rw [mem] at keep
  exact keep

end Discv5.PacketEncode.ARM64
