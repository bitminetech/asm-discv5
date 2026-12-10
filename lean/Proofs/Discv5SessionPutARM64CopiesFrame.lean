import Proofs.Discv5SessionPutARM64CopySource
import Proofs.Discv5SessionPutARM64CopyWrite
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem both_copies_frame {base stop : Address} {s : State}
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
    let first := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
    ∃ t events, Replay base stop s events t ∧ t.pc = sitePC base (42 : Site) ∧
      let second := (t.writeReg64 .lr (t.pc + 4#64)).setPC (t.pc + (-7128#64))
      Discv5.Copy.ARM64.Entry second → ¬Discv5.Copy.ARM64.Within second.pc 48 stop → t.pc ≠ stop →
      ∃ u trace, Replay base stop s trace u ∧ u.pc = sitePC base (43 : Site) ∧
        (∀ a, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination first) (Discv5.Copy.ARM64.size first) a →
          ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination second) (Discv5.Copy.ARM64.size second) a →
          u.mem.cells a = s.mem.cells a) ∧ (∀ a, u.mem.perm a = s.mem.perm a) := by
  dsimp only
  obtain ⟨t,events,first,tpc,_,_,_,_,image,live,_,frame,perm⟩ :=
    first_copy_setup_frame loaded running pc outside entry calleeStop separate stops
  refine ⟨t,events,first,tpc,?_⟩
  intro second secondStop callStop
  obtain ⟨u,tail,run,upc,_,_,_,frame2,perm2⟩ := second_copy_to_write image live tpc callStop second secondStop
  refine ⟨u,_,Replay.append first run,upc,?_,?_⟩
  · intro a apart1 apart2
    have b := frame2 a apart2
    have c := frame a apart1
    simpa [State.setPC,State.writeReg64] using b.trans c
  · intro a
    have b := perm2 a
    have c := perm a
    simpa [State.setPC,State.writeReg64] using b.trans c
end Discv5.SessionPut.ARM64
