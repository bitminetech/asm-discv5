import Proofs.Discv5SessionPutARM64EntrySecondSetup
import Proofs.Discv5SessionPutARM64CopyFramePolicy
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 16384 in
theorem second_copy_entry_from_facts {base : Address} (s t : State)
    (entry : Discv5.Copy.ARM64.Entry (secondCopyProxy base s))
    (pc : t.pc = sitePC base (42 : Site)) (sp : t.sp = (Discv5.Bucket.ARM64.stack s).base)
    (running : t.status = .Running) (originalRunning : s.status = .Running)
    (dst : t.readReg64 .x0 = (selectedAtEntry s+32#64)) (src : t.readReg64 .x1 = s.readReg64 .x2)
    (size : t.readReg64 .x2 = 32#64)
    (frame : ∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 x →
      ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 x → t.mem.cells x = s.mem.cells x)
    (policy : CopyFramePolicy (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) ((selectedAtEntry s+32#64)) (s.readReg64 .x2)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 x)) :
    Discv5.Copy.ARM64.Entry ((t.writeReg64 .lr (t.pc+4#64)).setPC (t.pc+(-7128#64))) := by
  let first := (t.writeReg64 .lr (t.pc+4#64)).setPC (t.pc+(-7128#64))
  have orig : Discv5.Copy.ARM64.Entry (first.setMem s.mem) := by
    apply copy_proxy_from_entry s _ _ _ _ _ _ entry
    · simp [first,State.setMem,State.setPC,State.writeReg64,pc]
    · simp [first,State.setMem,State.setPC,State.writeReg64,sp]
    · simp [first,State.setMem,State.setPC,State.writeReg64,running,originalRunning]
    · rfl
    · simpa [first,State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using dst
    · simpa [first,State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using src
    · simpa [first,State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using size
    · simp [first,State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pc]
  have f0 : first.readReg64 .x0 = (selectedAtEntry s+32#64) := by
    simpa [first,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using dst
  have f1 : first.readReg64 .x1 = s.readReg64 .x2 := by
    simpa [first,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using src
  have actualPolicy : CopyFramePolicy first.pc (Discv5.Copy.ARM64.continuation first) (first.readReg64 .x0) (first.readReg64 .x1)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 x) := by
    rw [f0,f1]
    simpa [first,Discv5.Copy.ARM64.continuation,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pc] using policy
  have grants := copy_frame_of_policy first first.pc (Discv5.Copy.ARM64.continuation first) (first.readReg64 .x0) (first.readReg64 .x1) _ actualPolicy rfl rfl rfl rfl (by simpa [first,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat size)
  have frameFirst : ∀ x, (¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 x) → first.mem.cells x = s.mem.cells x := by
    intro x h; exact frame x h.1 h.2.1 h.2.2
  exact copy_entry_from_frame s first _ orig frameFirst grants.1 grants.2.1 grants.2.2.1 grants.2.2.2
end Discv5.SessionPut.ARM64
