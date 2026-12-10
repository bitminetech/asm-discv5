import Proofs.Discv5SessionPutARM64FindTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Connect the selected register from the observed scan to the exact adapter
reference, using the actual checked lookup result and its memory frame. -/
theorem observed_selection_exact {s t : State} {trace : List Discv5.SessionFind.ARM64.Access}
    (entry : Discv5.SessionFind.ARM64.Entry s)
    (done : Discv5.SessionFind.ARM64.Completed s t trace)
    (savedContext : s.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context s)
    (dst : Address)
    (chosen : dst = (if t.readReg64 .x0 = 0#64 then
      scanSlot (t.mem.read64 (t.readReg64 (.gpr 28)+8#64)+0x30db0#64)
        (chooseFreeOrOldest (Discv5.SessionFind.ARM64.slotData s) 256 0 0)
      else t.readReg64 .x0)) :
    dst = scanSlot (Discv5.SessionFind.ARM64.table s)
      (selected (Discv5.SessionFind.ARM64.slotData s)
        (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s)) := by
  have result := ARM64.discv5_session_find.equal.reference s t trace entry done
  have loans := find_preserves_scan_loans entry done savedContext
  have table : t.mem.read64 (t.readReg64 (.gpr 28)+8#64)+0x30db0#64 = Discv5.SessionFind.ARM64.table s := by
    rw [loans.2.2.1]
    rfl
  rw [result,table] at chosen
  exact chosen.trans (exact_selected entry)
end Discv5.SessionPut.ARM64
