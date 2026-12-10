import Proofs.Discv5SessionPutARM64EntrySecondCopyReplay
import Proofs.Discv5SessionPutARM64WriteSafety
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 8192 in
theorem write_ready_from_original_state {base stop : Address} (s w : State) (slot : Address)
    (entry : WriteReady base stop (writeEntryProxy s slot))
    (sp : w.sp = (Discv5.Bucket.ARM64.stack s).base)
    (r21 : w.readReg64 (.gpr 21) = s.readReg64 .x3)
    (r22 : w.readReg64 (.gpr 22) = s.readReg64 .x4)
    (r23 : w.readReg64 (.gpr 23) = slot)
    (r28 : w.readReg64 (.gpr 28) = s.readReg64 .x0)
    (frame : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains x →
       ¬Discv5.Copy.ARM64.Within slot 64 x → w.mem.cells x =
       (s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6)).cells x)
    (safe : WriteSafety base s slot (fun x => ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains x ∧ ¬Discv5.Copy.ARM64.Within slot 64 x)) :
    WriteReady base stop w := by
  let v := writeEntryProxy s slot
  have original : WriteReady base stop (w.setMem v.mem) :=
    write_proxy_from_entry s v w slot entry (by rfl) sp r21 r22 r23 r28
  have frame0 : ∀ x, (¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains x ∧ ¬Discv5.Copy.ARM64.Within slot 64 x) → w.mem.cells x = v.mem.cells x := by
    intro x hx; exact frame x hx.1 hx.2
  exact write_ready_from_safe v w _ original frame0 (write_frame_safe_of_original s w slot _ safe sp r21 r22 r23 r28)
end Discv5.SessionPut.ARM64
