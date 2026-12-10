import Proofs.Discv5SessionPutARM64CopySource
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem first_copy_setup_input_regs {base stop : Address} {s : State}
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
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
    ∃ t events, Replay base stop s events t ∧ t.pc = sitePC base (42 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) + 32#64 ∧
      t.readReg64 .x1 = s.readReg64 (.gpr 20) ∧ t.readReg64 .x2 = 32#64 ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) ∧
      ImageLoaded base t.mem ∧ t.status = .Running ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      (∀ a, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, (r = 21 ∨ r = 22 ∨ r = 28) → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  dsimp only
  let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
  obtain ⟨u,trace,run,ret,status,_,bytes,kept,frame,perms⟩ := first_copy_replay_equal loaded running pc outside entry calleeStop
  have retpc : u.pc = sitePC base (39 : Site) := by
    rw [ret]
    simp [Discv5.Copy.ARM64.continuation, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, pc, sitePC]
    bv_omega
  have image : ImageLoaded base u.mem := copied_image loaded frame perms separate
  have r23 : u.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
    have h := copy_kept_reg kept 23 (by decide) (by decide) (by decide) (by decide)
    simpa [linked, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h
  have r20 : u.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := by
    have h := copy_kept_reg kept 20 (by decide) (by decide) (by decide) (by decide)
    simpa [linked, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h
  obtain ⟨tail,v,prep,vpc,x0,x1,x2,mem,vsp,vstatus,regs⟩ := prepare_second_copy_regs image status retpc stops
  refine ⟨v,_,Replay.append run prep,vpc,x0.trans (congrArg (fun q => q+32#64) r23),x1.trans r20,x2,by simpa [mem] using bytes,mem ▸ image,vstatus.trans status,(regs 23 (by decide) (by decide) (by decide)).trans r23, ?_, ?_, ?_, ?_⟩
  · intro a apart; simpa [mem,linked,State.setPC,State.writeReg64] using frame a apart
  · intro a; simpa [mem,linked,State.setPC,State.writeReg64] using perms a



  · have usp := congrArg State.sp kept
    simpa [linked,Discv5.Copy.ARM64.kept,State.setPC,State.writeReg64] using vsp.trans usp

  · intro r hr
    rcases hr with rfl | rfl | rfl
    · have h1 := regs 21 (by decide) (by decide) (by decide)
      have h2 := copy_kept_reg kept 21 (by decide) (by decide) (by decide) (by decide)
      simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using h1.trans h2
    · have h1 := regs 22 (by decide) (by decide) (by decide)
      have h2 := copy_kept_reg kept 22 (by decide) (by decide) (by decide) (by decide)
      simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using h1.trans h2
    · have h1 := regs 28 (by decide) (by decide) (by decide)
      have h2 := copy_kept_reg kept 28 (by decide) (by decide) (by decide) (by decide)
      simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using h1.trans h2
end Discv5.SessionPut.ARM64
