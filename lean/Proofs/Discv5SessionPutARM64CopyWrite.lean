import Proofs.Discv5SessionPutARM64Calls
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem second_copy_to_write {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (42 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))).pc 48 stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))
    ∃ t events, Replay base stop s events t ∧ t.pc = sitePC base (43 : Site) ∧ t.status = .Running ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) ∧
      Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept linked ∧
      (∀ a, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) a →
        t.mem.cells a = linked.mem.cells a) ∧ ∀ a, t.mem.perm a = linked.mem.perm a := by
  dsimp only
  obtain ⟨t,events,run,tpc,status,_,bytes,kept,frame,perm⟩ :=
    second_copy_replay_equal loaded running pc outside entry calleeStop
  refine ⟨t,events,run,?_,status,bytes,kept,frame,perm⟩
  have cont : Discv5.Copy.ARM64.continuation ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))) = sitePC base (43 : Site) := by
    simp [Discv5.Copy.ARM64.continuation,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pc,sitePC]
    bv_omega
  exact tpc.trans cont

theorem copy_write_keeps {s t : State}
    (kept : Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64)))) :
    t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧ t.sp = s.sp := by
  have h21 := copy_kept_reg kept 21 (by decide) (by decide) (by decide) (by decide)
  have h22 := copy_kept_reg kept 22 (by decide) (by decide) (by decide) (by decide)
  have h23 := copy_kept_reg kept 23 (by decide) (by decide) (by decide) (by decide)
  have h28 := copy_kept_reg kept 28 (by decide) (by decide) (by decide) (by decide)
  have hs := congrArg State.sp kept
  simpa [Discv5.Copy.ARM64.kept,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using And.intro h21 (And.intro h22 (And.intro h23 (And.intro h28 hs)))
end Discv5.SessionPut.ARM64
