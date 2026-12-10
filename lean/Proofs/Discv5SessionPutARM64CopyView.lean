import Proofs.Discv5SessionPutARM64CopyEntryTransfer
import Proofs.Discv5SessionPutARM64SelectionInputs
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def selectedAtEntry (s : State) : Address :=
  scanSlot (Discv5.SessionFind.ARM64.table s)
    (selected (Discv5.SessionFind.ARM64.slotData s) (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s))

def firstCopyProxy (base : Address) (s : State) : State :=
  copyEntryProxy s (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64)
    (Discv5.Bucket.ARM64.stack s).base (selectedAtEntry s) (s.readReg64 .x1)

def secondCopyProxy (base : Address) (s : State) : State :=
  copyEntryProxy s (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64)
    (Discv5.Bucket.ARM64.stack s).base (selectedAtEntry s+32#64) (s.readReg64 .x2)

theorem first_copy_proxy_from_entry {base : Address} (s t : State)
    (entry : Discv5.Copy.ARM64.Entry (firstCopyProxy base s)) (running : s.status = .Running)
    (pc : t.pc = sitePC base (38 : Site)) (sp : t.sp = (Discv5.Bucket.ARM64.stack s).base) (live : t.status = .Running)
    (slot : t.readReg64 (.gpr 23) = selectedAtEntry s) (dst : t.readReg64 .x0 = t.readReg64 (.gpr 23))
    (src : t.readReg64 .x1 = s.readReg64 .x1) (len : t.readReg64 .x2 = 32#64) :
    Discv5.Copy.ARM64.Entry (((t.writeReg64 .lr (t.pc+4#64)).setPC (t.pc+(-7112#64))).setMem s.mem) := by
  apply copy_proxy_from_entry s _ _ _ _ _ _ entry
  · simp [State.setMem,State.setPC,State.writeReg64,pc]
  · simp [State.setMem,State.setPC,State.writeReg64,sp]
  · simp [State.setMem,State.setPC,State.writeReg64,live,running]
  · rfl
  · simpa [State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using dst.trans slot
  · simpa [State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using src
  · simpa [State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using len
  · simp [State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pc]

theorem second_copy_proxy_from_entry {base : Address} (s u : State)
    (entry : Discv5.Copy.ARM64.Entry (secondCopyProxy base s)) (running : s.status = .Running)
    (pc : u.pc = sitePC base (42 : Site)) (sp : u.sp = (Discv5.Bucket.ARM64.stack s).base) (live : u.status = .Running)
    (dst : u.readReg64 .x0 = selectedAtEntry s+32#64) (src : u.readReg64 .x1 = s.readReg64 .x2) (len : u.readReg64 .x2 = 32#64) :
    Discv5.Copy.ARM64.Entry (((u.writeReg64 .lr (u.pc+4#64)).setPC (u.pc+(-7128#64))).setMem s.mem) := by
  apply copy_proxy_from_entry s _ _ _ _ _ _ entry
  · simp [State.setMem,State.setPC,State.writeReg64,pc]
  · simp [State.setMem,State.setPC,State.writeReg64,sp]
  · simp [State.setMem,State.setPC,State.writeReg64,live,running]
  · rfl
  · simpa [State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using dst
  · simpa [State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using src
  · simpa [State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using len
  · simp [State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pc]
end Discv5.SessionPut.ARM64
