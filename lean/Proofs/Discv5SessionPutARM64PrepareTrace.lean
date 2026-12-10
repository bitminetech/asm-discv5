import Proofs.Discv5SessionPutARM64PrepareLength
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_move eval_constant write_same write_other eval_add)
set_option linter.unusedSimpArgs false

theorem prepare_first_copy_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (35 : Site))
    (stops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (35 : Site),none,none⟩,⟨sitePC base (36 : Site),none,none⟩,⟨sitePC base (37 : Site),none,none⟩] ∧ t.pc = sitePC base (38 : Site) ∧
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
  refine ⟨_,t,run,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,a,b,c,u,v,ea,eb,writeAt,State.setPC,State.writeReg64,pc,sitePC] <;> try bv_omega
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


theorem prepare_second_copy_regs_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (39 : Site))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (39 : Site),none,none⟩,⟨sitePC base (40 : Site),none,none⟩,⟨sitePC base (41 : Site),none,none⟩] ∧ t.pc = sitePC base (42 : Site) ∧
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
  refine ⟨_,t,run,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,a,b,c,u,v,ea,eb,writeAt,State.setPC,State.writeReg64,pc,sitePC] <;> try bv_omega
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


end Discv5.SessionPut.ARM64
