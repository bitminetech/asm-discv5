import Proofs.Discv5SessionPutARM64CopyReturn
import Proofs.Discv5SessionPutARM64PrepareRegs
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem both_copies_through_return {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))).pc 48 stop)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Copy.ARM64.Within
        (Discv5.Copy.ARM64.destination ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (Discv5.Copy.ARM64.size ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ t events, Replay base stop s events t ∧ t.pc = sitePC base (42 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) + 32#64 ∧
      t.readReg64 .x1 = s.readReg64 (.gpr 20) ∧ t.readReg64 .x2 = 32#64 ∧
      let linked := (t.writeReg64 .lr (t.pc + 4#64)).setPC (t.pc + (-7128#64))
      Discv5.Copy.ARM64.Entry linked → ¬Discv5.Copy.ARM64.Within linked.pc 48 stop → t.pc ≠ stop →
      ∃ u initialTrace, Replay base stop s initialTrace u ∧ u.pc = sitePC base (43 : Site) ∧
        (WriteReady base stop u → ∃ v trace, Replay base stop s trace v ∧
          v.pc = (finalWriteMem u).read64 (u.sp+8#64) ∧ v.sp = u.sp+96#64 ∧
          v.mem = finalWriteMem u ∧ v.readReg64 .x0 = s.readReg64 (.gpr 23)) := by
  obtain ⟨t,events,first,tpc,x0,x1,x2,_,image,live,slot⟩ :=
    first_copy_then_second_setup_kept loaded running pc outside entry calleeStop separate stops
  refine ⟨t,events,first,tpc,x0,x1,x2,?_⟩
  dsimp only
  intro second secondStop callStop
  obtain ⟨u,tail,run,upc,next⟩ := second_copy_through_return image live tpc callStop second secondStop
  refine ⟨u,_,Replay.append first run,upc,?_⟩
  intro ready
  obtain ⟨v,last,ret,vpc,vsp,vmem,vx0⟩ := next ready
  exact ⟨v,_,Replay.append first ret,vpc,vsp,vmem,vx0.trans slot⟩
end Discv5.SessionPut.ARM64
