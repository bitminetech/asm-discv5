import Proofs.Discv5SessionPutARM64CopySourceSP
import Proofs.Discv5SessionPutARM64CopyWrite
import Proofs.Discv5SessionPutARM64SlotFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem both_copies_slot_frame_sp {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))).pc 48 stop)
    (dst : s.readReg64 .x0 = s.readReg64 (.gpr 23)) (len : s.readReg64 .x2 = 32#64)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Copy.ARM64.Within
        (Discv5.Copy.ARM64.destination ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (Discv5.Copy.ARM64.size ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ t events, Replay base stop s events t ∧ t.pc = sitePC base (42 : Site) ∧
      let second := (t.writeReg64 .lr (t.pc + 4#64)).setPC (t.pc + (-7128#64))
      Discv5.Copy.ARM64.Entry second → ¬Discv5.Copy.ARM64.Within second.pc 48 stop → t.pc ≠ stop →
      ∃ u trace, Replay base stop s trace u ∧ u.pc = sitePC base (43 : Site) ∧ u.status = .Running ∧
        u.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
        (∀ a, ¬Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 23)) 64 a → u.mem.cells a = s.mem.cells a) ∧ (∀ a, u.mem.perm a = s.mem.perm a) ∧ u.sp = s.sp := by
  dsimp only
  obtain ⟨t,events,first,tpc,x0,_,x2,_,image,live,slot,frame,perm,tsp⟩ :=
    first_copy_setup_frame_sp loaded running pc outside entry calleeStop separate stops
  refine ⟨t,events,first,tpc,?_⟩
  intro second secondStop callStop
  obtain ⟨u,tail,run,upc,ulive,_,kept,frame2,perm2⟩ := second_copy_to_write image live tpc callStop second secondStop
  have keep := copy_write_keeps kept
  refine ⟨u,_,Replay.append first run,upc,ulive,keep.2.2.1.trans slot,?_,?_,?_⟩
  · intro a apart
    obtain ⟨apart1,apart2⟩ := outside_slot_copies (s.readReg64 (.gpr 23)) a apart
    simp [State.readReg64,RegFile.read] at dst len x0 x2
    have b := frame2 a (by simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,x0,x2] using apart2)
    have c := frame a (by simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,dst,len] using apart1)
    simpa [State.setPC,State.writeReg64] using b.trans c
  · intro a
    have b := perm2 a
    have c := perm a
    simpa [State.setPC,State.writeReg64] using b.trans c
  · exact keep.2.2.2.2.trans tsp
end Discv5.SessionPut.ARM64
