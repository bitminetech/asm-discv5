import Proofs.Discv5SessionPutARM64StoreFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem first_copy_call_classified {base stop : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (away : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7112#64))))
    (done : Discv5.Copy.ARM64.Completed ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7112#64))) t events)
    (outside : ¬Discv5.Copy.ARM64.Within ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7112#64))).pc 48 stop) :
    PatchClassified base stop s ([observe s (.bl (-7112))] ++ events.map copyAccess) t := by
  obtain ⟨_,_,branch,_,_,_⟩ := first_copy_equal loaded live pc away entry
  exact (parent_single_classified branch 38 loaded pc).append (checked_copy_classified entry done outside)

theorem second_copy_call_classified {base stop : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base (42 : Site)) (away : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7128#64))))
    (done : Discv5.Copy.ARM64.Completed ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7128#64))) t events)
    (outside : ¬Discv5.Copy.ARM64.Within ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7128#64))).pc 48 stop) :
    PatchClassified base stop s ([observe s (.bl (-7128))] ++ events.map copyAccess) t := by
  obtain ⟨_,_,branch,_,_,_⟩ := second_copy_equal loaded live pc away entry
  exact (parent_single_classified branch 42 loaded pc).append (checked_copy_classified entry done outside)
end Discv5.SessionPut.ARM64
