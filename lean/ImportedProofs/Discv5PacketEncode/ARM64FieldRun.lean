import ImportedProofs.Discv5PacketEncode.ARM64Fields
import ImportedProofs.Discv5PacketEncode.ARM64PayloadRun

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}


variable {l : Layout} {i : Input}

theorem field_copy (proof : Equal Copy.ARM64.requirements) (f : Field)
    (rel : Relocations base p calls) (start : Cursor base calls (fieldSite f) s)
    (head : s.readReg64 (.gpr 19) = l.head) (out : s.readReg64 (.gpr 23) = l.packet.base)
    (before : previous l s f) (v : l.Valid i) (loan : f.Loan l)
    (source : InputBytes s.mem l i) (use : f.active l i)
    (rights : CopyRights base p (s) (nativeRegion l.inputArea) (nativeRegion (f.owner l))) :
    let q := setupField s f
    let u := copyStart base p (fieldTransfer f) q
    Path base calls s (fieldSetupTrace s f ++ [(q,.bl ((fieldTransfer f).disp base p))]) u ∧
    ∃ t trace, CopyEffect u t trace ∧
      Cursor base calls (fieldTransfer f).resume t ∧
      t.readReg64 .x0 = f.dst l + f.count ∧ t.sp = s.sp ∧
      Bytes t.mem (f.dst l) (f.bytes i) := by
  let q := setupField s f
  obtain ⟨path,pc,d,r,n,mem,stack⟩ := field_path f rel start head out before
  have dest : (fieldTransfer f).target p = p.copy := by cases f <;> rfl
  have held : CopyRights base p (q) (nativeRegion l.inputArea) (nativeRegion (f.owner l)) := by
    cases f <;> exact ⟨rights.code,rights.stack,rights.image,rights.fit,
      rights.separate,rights.child,rights.text,rights.read,
      rights.write⟩
  have payload : Payload q.mem (nativeRegion l.inputArea) (nativeRegion (f.owner l)) (f.dst l) (f.src l) f.count (f.bytes i) := by
    unfold q; rw [mem]
    exact Payload.field v loan source use
  obtain ⟨jump,t,trace,effect,resume,endPtr,sp,bytes⟩ :=
    payload_run proof rel pc dest held d r n payload
  exact ⟨path.append jump,t,trace,effect,resume,endPtr,sp.trans stack,bytes⟩

end Discv5.PacketEncode.ARM64
