import ImportedProofs.Discv5PacketEncode.X86_64Fields
import ImportedProofs.Discv5PacketEncode.X86_64PayloadRun

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

theorem field_copy (proof : Equal Copy.X86_64.requirements) (f : Field)
    (rel : Relocations base p calls) (start : Cursor base calls (fieldSite f) s)
    (head : s.regs.rbx = l.head) (out : s.regs.r14 = l.packet.base)
    (before : previous l s f) (v : l.Valid i) (loan : f.Loan l)
    (source : InputBytes (byteView s.mem) l i) (use : f.active l i)
    (rights : CopyRights base p g (s) (nativeRegion l.inputArea) (nativeRegion (f.owner l)) (sitePC base (fieldTransfer f).resume)) :
    let q := setupField s f
    let u := copyStart base p (fieldTransfer f) q
    Path base s (fieldSetupTrace s f ++ [(q,⟨.call (.rel ((fieldTransfer f).disp base p)),5⟩)]) u ∧
    ∃ t trace, CopyEffect g u t trace ∧
      Cursor base calls (fieldTransfer f).resume t ∧
      t.regs.rax = f.dst l + f.count ∧ t.regs.rsp = s.regs.rsp ∧
      Bytes (byteView t.mem) (f.dst l) (f.bytes i) := by
  let q := setupField s f
  obtain ⟨path,pc,d,r,n,mem,stack⟩ := field_path f rel start head out before
  have dest : (fieldTransfer f).target p = p.copy := by cases f <;> rfl
  have held : CopyRights base p g (q) (nativeRegion l.inputArea) (nativeRegion (f.owner l)) (sitePC base (fieldTransfer f).resume) := by
    cases f <;> exact ⟨rights.code,rights.direction,rights.target,rights.image,
      rights.fit,rights.child,rights.separate,rights.slot,
      rights.align,rights.childSafe,rights.codeSafe,rights.inputSafe,
      rights.outputSafe,rights.outside,rights.canonicalReturn,rights.returnExec,
      rights.exec,rights.read,rights.readStack,rights.write⟩
  have payload : Payload (byteView q.mem) (nativeRegion l.inputArea) (nativeRegion (f.owner l)) (f.dst l) (f.src l) f.count (f.bytes i) := by
    unfold q; rw [mem]
    exact Payload.field v loan source use
  obtain ⟨jump,t,trace,effect,resume,endPtr,sp,bytes⟩ :=
    payload_run proof rel pc dest held d r n payload
  exact ⟨path.append jump,t,trace,effect,resume,endPtr,sp.trans stack,bytes⟩

end Discv5.PacketEncode.X86_64
