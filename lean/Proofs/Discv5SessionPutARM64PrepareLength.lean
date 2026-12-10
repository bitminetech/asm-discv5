import Proofs.Discv5SessionPutARM64PrepareRegs
import Proofs.Discv5SessionPutARM64CopyCallLength
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_move eval_constant write_same write_other eval_add)

theorem prepare_second_copy_regs_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (39 : Site))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ trace.length = 3 ∧ t.pc = sitePC base (42 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) + 32#64 ∧
      t.readReg64 .x1 = s.readReg64 (.gpr 20) ∧ t.readReg64 .x2 = 32#64 ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  let a : Instr := .addSubImm .W64 .ADD .x0 (.gpr 23) 32 false
  let b : Instr := .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0
  let c : Instr := .moveWide .W64 .MOVZ .x2 32 0
  let u := (program base).evalInst a s
  let v := (program base).evalInst b u
  let t := (program base).evalInst c v
  have deca : instructions[39]! = a := by decide +kernel
  have decb : instructions[40]! = b := by decide +kernel
  have decc : instructions[41]! = c := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [deca] using fetch_image loaded (39 : Site)
  have ea : u = writeAt s 0 (s.readReg64 (.gpr 23) + 32#64) (s.pc+4#64) := eval_add s 0 23 32 (by decide)
  have eb : v = writeAt u 1 (u.readReg64 (.gpr 20)) (u.pc+4#64) := eval_move u 1 20 (by decide)
  have ec : t = writeAt v 2 32#64 (v.pc+4#64) := eval_constant v 2 32 (by decide)
  have uf : u.pc = sitePC base (40 : Site) ∧ u.mem = s.mem ∧ u.status = s.status := by
    rw [ea]; simp [writeAt, State.setPC, State.writeReg64,pc,sitePC]; bv_omega
  have vf : v.pc = sitePC base (41 : Site) ∧ v.mem = s.mem ∧ v.status = s.status := by
    rw [eb]; simp [writeAt, State.setPC, State.writeReg64,uf,sitePC]; bv_omega
  have f2 : (program base).fetchMem u.mem u.pc = some b := by rw [uf.1,uf.2.1]; simpa only [decb] using fetch_image loaded (40 : Site)
  have f3 : (program base).fetchMem v.mem v.pc = some c := by rw [vf.1,vf.2.1]; simpa only [decc] using fetch_image loaded (41 : Site)
  have run : Replay base stop s [observe s a,observe u b,observe v c] t :=
    .next running (pc ▸ stops 39 (by decide) (by decide)) f1
      (.next (uf.2.2.trans running) (uf.1 ▸ stops 40 (by decide) (by decide)) f2
        (.next (vf.2.2.trans running) (vf.1 ▸ stops 41 (by decide) (by decide)) f3 (.done _)))
  refine ⟨_,t,run,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ec]; simp [writeAt, State.setPC, State.writeReg64,vf,sitePC]; bv_omega
  · change t.readReg64 (.gpr 0) = _
    rw [ec, write_other v 2 0 _ _ (by decide), eb,
      write_other u 1 0 _ _ (by decide), ea, write_same s 0 _ _ (by decide)]
  · change t.readReg64 (.gpr 1) = _
    rw [ec, write_other v 2 1 _ _ (by decide), eb, write_same u 1 _ _ (by decide),
      ea, write_other s 0 20 _ _ (by decide)]
  · change t.readReg64 (.gpr 2) = _
    rw [ec, write_same v 2 _ _ (by decide)]
  · rw [ec]; simpa [writeAt, State.setPC, State.writeReg64] using vf.2.1
  · rw [ec,eb,ea]; rfl
  · rw [ec]; simpa [writeAt, State.setPC, State.writeReg64] using vf.2.2

  · intro r h0 h1 h2
    rw [ec, write_other v 2 r _ _ h2, eb, write_other u 1 r _ _ h1, ea, write_other s 0 r _ _ h0]


theorem first_copy_then_second_setup_kept_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop) (size32 : s.readReg64 .x2 = 32#64)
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
    ∃ t events, Replay base stop s events t ∧ events.length = 32 ∧ t.pc = sitePC base (42 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) + 32#64 ∧
      t.readReg64 .x1 = s.readReg64 (.gpr 20) ∧ t.readReg64 .x2 = 32#64 ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) ∧
      ImageLoaded base t.mem ∧ t.status = .Running ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  dsimp only
  let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
  obtain ⟨u,trace,run,tlen,ret,status,_,bytes,kept,frame,perms⟩ := first_copy_replay_equal_length loaded running pc outside size32 entry calleeStop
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
  obtain ⟨tail,v,prep,plen,vpc,x0,x1,x2,mem,_,vstatus,regs⟩ := prepare_second_copy_regs_length image status retpc stops
  exact ⟨v,_,Replay.append run prep,by simp [tlen,plen],vpc,x0.trans (congrArg (fun q => q+32#64) r23),x1.trans r20,x2,by simpa [mem] using bytes,mem ▸ image,vstatus.trans status,(regs 23 (by decide) (by decide) (by decide)).trans r23⟩


theorem prepare_first_copy_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (35 : Site))
    (stops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ trace.length = 3 ∧ t.pc = sitePC base (38 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) ∧
      t.readReg64 .x1 = s.readReg64 (.gpr 19) ∧ t.readReg64 .x2 = 32#64 ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let a : Instr := .logicalShift .W64 .ORR .x0 .xzr (.gpr 23) .LSL 0
  let b : Instr := .logicalShift .W64 .ORR .x1 .xzr (.gpr 19) .LSL 0
  let c : Instr := .moveWide .W64 .MOVZ .x2 32 0
  let u := (program base).evalInst a s
  let v := (program base).evalInst b u
  let t := (program base).evalInst c v
  have deca : instructions[35]! = a := by decide +kernel
  have decb : instructions[36]! = b := by decide +kernel
  have decc : instructions[37]! = c := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [deca] using fetch_image loaded (35 : Site)
  have ea : u = writeAt s 0 (s.readReg64 (.gpr 23)) (s.pc+4#64) := eval_move s 0 23 (by decide)
  have eb : v = writeAt u 1 (u.readReg64 (.gpr 19)) (u.pc+4#64) := eval_move u 1 19 (by decide)
  have ec : t = writeAt v 2 32#64 (v.pc+4#64) := eval_constant v 2 32 (by decide)
  have uf : u.pc = sitePC base (36 : Site) ∧ u.mem = s.mem ∧ u.status = s.status := by
    rw [ea]; simp [writeAt, State.setPC, State.writeReg64,pc,sitePC]; bv_omega
  have vf : v.pc = sitePC base (37 : Site) ∧ v.mem = s.mem ∧ v.status = s.status := by
    rw [eb]; simp [writeAt, State.setPC, State.writeReg64,uf,sitePC]; bv_omega
  have f2 : (program base).fetchMem u.mem u.pc = some b := by rw [uf.1,uf.2.1]; simpa only [decb] using fetch_image loaded (36 : Site)
  have f3 : (program base).fetchMem v.mem v.pc = some c := by rw [vf.1,vf.2.1]; simpa only [decc] using fetch_image loaded (37 : Site)
  have run : Replay base stop s [observe s a,observe u b,observe v c] t :=
    .next running (pc ▸ stops 35 (by decide) (by decide)) f1
      (.next (uf.2.2.trans running) (uf.1 ▸ stops 36 (by decide) (by decide)) f2
        (.next (vf.2.2.trans running) (vf.1 ▸ stops 37 (by decide) (by decide)) f3 (.done _)))
  refine ⟨_,t,run,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ec]; simp [writeAt, State.setPC, State.writeReg64,vf,sitePC]; bv_omega
  · change t.readReg64 (.gpr 0) = _
    rw [ec, write_other v 2 0 _ _ (by decide), eb,
      write_other u 1 0 _ _ (by decide), ea, write_same s 0 _ _ (by decide)]
  · change t.readReg64 (.gpr 1) = _
    rw [ec, write_other v 2 1 _ _ (by decide), eb, write_same u 1 _ _ (by decide),
      ea, write_other s 0 19 _ _ (by decide)]
  · change t.readReg64 (.gpr 2) = _
    rw [ec, write_same v 2 _ _ (by decide)]
  · rw [ec]; simpa [writeAt, State.setPC, State.writeReg64] using vf.2.1
  · rw [ec,eb,ea]; rfl
  · rw [ec]; simpa [writeAt, State.setPC, State.writeReg64] using vf.2.2
  · intro r h0 h1 h2
    rw [ec, write_other v 2 r _ _ h2, eb, write_other u 1 r _ _ h1,
      ea, write_other s 0 r _ _ h0]

end Discv5.SessionPut.ARM64
