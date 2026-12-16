import ImportedProofs.Discv5PacketEncode.X86_64DispatchKeep
import ImportedProofs.Discv5PacketEncode.ClearPrefix
import ImportedProofs.Discv5PacketEncode.X86_64CopyFrame
import ImportedProofs.Discv5PacketEncode.X86_64SegmentRun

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

theorem clear_field {xs : List UInt8} (k : Field) (proof : Equal Copy.X86_64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (fieldSite k) s)
    (head : s.regs.rbx = l.head) (out : s.regs.r14 = l.packet.base)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (before : previous l s k) (use : k.active l i) (header : k ≠ .wireIV)
    (pos : 552 + xs.length = k.outputOffset) (prior : ClearPrefix (byteView s.mem) l i xs)
    (rights : CopyRights base p g (s) (nativeRegion l.inputArea) (nativeRegion (k.owner l)) (sitePC base (fieldTransfer k).resume)) :
    let q := setupField s k
    let u := copyStart base p (fieldTransfer k) q
    Path base s (fieldSetupTrace s k ++ [(q,⟨.call (.rel ((fieldTransfer k).disp base p)),5⟩)]) u ∧
    ∃ t trace, CopyEffect g u t trace ∧
      Cursor base calls (fieldTransfer k).resume t ∧
      t.regs.rax = k.dst l + k.count ∧ t.regs.rsp = s.regs.rsp ∧
      Preserved s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      ClearPrefix (byteView t.mem) l i (xs ++ k.bytes i) := by
  have room := sizes.prefix_room.1
  rw [sizes.clearLen] at room
  have loan := Field.loan w.valid (by omega) k
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    field_copy proof k rel start head out before w.valid loan prior.args.toInputBytes use rights
  obtain ⟨_,_,d,_,n,mem,saved⟩ := field_path k rel start head out before
  have fit : Region.Valid ⟨k.dst l,k.count.toNat⟩ := by rw [k.exact_count]; exact loan.dstValid
  have keep := copy_frame (l := l) (f := f) (text := text) effect d n fit w.stack arch (saved.trans sp)
  rw [mem] at keep
  let q := setupField s k
  have body := keep.outside_stack w (by
    intro b h
    rw [k.exact_count] at h
    have dest := loan.dstInside b h
    rw [if_neg header] at dest
    exact .inl dest.1)
  have setup : Preserved s q := field_keep k
  have jump : Preserved q (copyStart base p (fieldTransfer k) q) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,endPtr,stack,(setup.trans jump).trans (copy_preserved effect),body,
    prior.field w k header pos keep copied⟩

end Discv5.PacketEncode.X86_64
