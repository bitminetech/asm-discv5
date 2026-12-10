import Proofs.Discv5SessionPutARM64Image
import Proofs.Discv5NodeCountARM64Step
import Reference.Discv5SessionPut

namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_load64 eval_move eval_constant write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)
set_option maxHeartbeats 1000000

/-- The missing-session path reads the state pointer from scratch. -/
theorem scan_state_load {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (18 : Site)) (outside : s.pc ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 28) + 8#64) 8 = true) :
    Replay base stop s [⟨s.pc, some (s.readReg64 (.gpr 28) + 8#64, 8), none⟩]
      (writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 28) + 8#64)) (s.pc + 4#64)) := by
  let i : Instr := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 8)
  have code : instructions[18]! = i := by decide +kernel
  have fetched : (program base).fetchMem s.mem s.pc = some i := by
    rw [pc]
    simpa only [code] using fetch_image loaded (18 : Site)
  have effect : (program base).evalInst i s =
      writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 28) + 8#64)) (s.pc + 4#64) := by
    exact eval_load64 s 9 28 8 (by decide) readable
  have observed : observe s i = ⟨s.pc, some (s.readReg64 (.gpr 28) + 8#64, 8), none⟩ := rfl
  rw [← observed, ← effect]
  exact .next running outside fetched (.done _)


/-- One actual loop iteration starts by reading the current slot marker.
The readable loan is explicit; the caller must establish it for each slot. -/
theorem scan_marker_load {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (26 : Site)) (outside : s.pc ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 23) + 64#64) 8 = true) :
    Replay base stop s [⟨s.pc, some (s.readReg64 (.gpr 23) + 64#64, 8), none⟩]
      (writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 23) + 64#64)) (s.pc + 4#64)) := by
  let i : Instr := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 64)
  have code : instructions[26]! = i := by decide +kernel
  have fetched : (program base).fetchMem s.mem s.pc = some i := by
    rw [pc]
    simpa only [code] using fetch_image loaded (26 : Site)
  have effect : (program base).evalInst i s =
      writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 23) + 64#64)) (s.pc + 4#64) := by
    exact eval_load64 s 9 23 64 (by decide) readable
  have observed : observe s i = ⟨s.pc, some (s.readReg64 (.gpr 23) + 64#64, 8), none⟩ := rfl
  rw [← observed, ← effect]
  exact .next running outside fetched (.done _)

/-- An occupied-slot iteration reads the current oldest marker.
The readable loan is explicit; the caller must establish it for each slot. -/
theorem scan_oldest_load {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (28 : Site)) (outside : s.pc ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 25) + 64#64) 8 = true) :
    Replay base stop s [⟨s.pc, some (s.readReg64 (.gpr 25) + 64#64, 8), none⟩]
      (writeAt s 10 (s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)) (s.pc + 4#64)) := by
  let i : Instr := .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 25) 64)
  have code : instructions[28]! = i := by decide +kernel
  have fetched : (program base).fetchMem s.mem s.pc = some i := by
    rw [pc]
    simpa only [code] using fetch_image loaded (28 : Site)
  have effect : (program base).evalInst i s =
      writeAt s 10 (s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)) (s.pc + 4#64) := by
    exact eval_load64 s 10 25 64 (by decide) readable
  have observed : observe s i = ⟨s.pc, some (s.readReg64 (.gpr 25) + 64#64, 8), none⟩ := rfl
  rw [← observed, ← effect]
  exact .next running outside fetched (.done _)


/-- The loaded marker controls the free-slot branch at the next instruction. -/
theorem scan_free_branch {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (27 : Site)) (outside : s.pc ≠ stop) :
    Replay base stop s [⟨s.pc, none, none⟩]
      (s.setPC (if s.readReg64 (.gpr 9) = 0#64 then sitePC base (35 : Site)
        else sitePC base (28 : Site))) := by
  let i : Instr := .cbz .W64 false (.gpr 9) 32
  have code : instructions[27]! = i := by decide +kernel
  have fetched : (program base).fetchMem s.mem s.pc = some i := by
    rw [pc]
    simpa only [code] using fetch_image loaded (27 : Site)
  have effect : (program base).evalInst i s =
      s.setPC (if s.readReg64 (.gpr 9) = 0#64 then sitePC base (35 : Site)
        else sitePC base (28 : Site)) := by
    change (if s.readReg64 (.gpr 9) == 0#64 then s.setPC (s.pc + 32#64)
      else s.setPC (s.pc + 4#64)) = _
    rw [pc]
    by_cases zero : s.readReg64 (.gpr 9) = 0#64 <;> simp only [zero, beq_self_eq_true,
      beq_iff_eq, ↓reduceIte, sitePC] <;> congr 1 <;> bv_omega
  have observed : observe s i = ⟨s.pc, none, none⟩ := rfl
  rw [← observed, ← effect]
  exact .next running outside fetched (.done _)

/-- Actual two-instruction free-slot probe, including its read address. -/
theorem scan_probe {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (26 : Site)) (outside : s.pc ≠ stop)
    (branchOutside : sitePC base (27 : Site) ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 23) + 64#64) 8 = true) :
    let marker := s.mem.read64 (s.readReg64 (.gpr 23) + 64#64)
    let u := writeAt s 9 marker (s.pc + 4#64)
    Replay base stop s [⟨s.pc, some (s.readReg64 (.gpr 23) + 64#64, 8), none⟩,
      ⟨sitePC base (27 : Site), none, none⟩]
      (u.setPC (if marker = 0#64 then sitePC base (35 : Site) else sitePC base (28 : Site))) := by
  dsimp only
  let marker := s.mem.read64 (s.readReg64 (.gpr 23) + 64#64)
  let u := writeAt s 9 marker (s.pc + 4#64)
  have umem : u.mem = s.mem := rfl
  have urun : u.status = .Running := running
  have upc : u.pc = sitePC base (27 : Site) := by
    change s.pc + 4#64 = _
    rw [pc]
    simp only [sitePC]
    bv_omega
  have v : u.readReg64 (.gpr 9) = marker := write_same s 9 marker (s.pc + 4#64) (by decide)
  have first := scan_marker_load loaded running pc outside readable
  have second := scan_free_branch (umem ▸ loaded) urun upc (upc ▸ branchOutside)
  rw [v, upc] at second
  exact first.append second

/-- Unsigned comparison retains the earlier oldest slot on equal markers. -/
theorem compare_select (s : State) (base : Address) :
    let p := Program.ofWords base []
    let u := p.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) s
    let t := p.evalInst (.condSelect .W64 .CSEL (.gpr 25) (.gpr 23) (.gpr 25) .CC) u
    t.readReg64 (.gpr 25) =
      if (s.readReg64 (.gpr 9)).toNat < (s.readReg64 (.gpr 10)).toNat
        then s.readReg64 (.gpr 23) else s.readReg64 (.gpr 25) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, execCondSelect,
    ConditionHolds, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write, shiftVal, shift64]
  change (if (compareFlags (s.regs.regs 9#5) (s.regs.regs 10#5)).c = false then _ else _) = _
  rw [compare_carry]
  simp only [decide_eq_false_iff_not]
  split <;> split <;> simp_all <;> omega

/-- Fetched comparison and conditional select implement the oldest update. -/
theorem compare_select_replay {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (29 : Site))
    (stop29 : sitePC base (29 : Site) ≠ stop)
    (stop30 : sitePC base (30 : Site) ≠ stop) :
    let a : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0
    let b : Instr := .condSelect .W64 .CSEL (.gpr 25) (.gpr 23) (.gpr 25) .CC
    let u := (program base).evalInst a s
    let t := (program base).evalInst b u
    Replay base stop s [observe s a, observe u b] t ∧
      t.readReg64 (.gpr 25) =
        if (s.readReg64 (.gpr 9)).toNat < (s.readReg64 (.gpr 10)).toNat
          then s.readReg64 (.gpr 23) else s.readReg64 (.gpr 25) := by
  dsimp only
  let a : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0
  let b : Instr := .condSelect .W64 .CSEL (.gpr 25) (.gpr 23) (.gpr 25) .CC
  let u := (program base).evalInst a s
  have da : instructions[29]! = a := by decide +kernel
  have db : instructions[30]! = b := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by
    rw [pc]
    simpa only [da] using fetch_image loaded (29 : Site)
  have upc : u.pc = sitePC base (30 : Site) := by
    simp [u, a, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState, pc, sitePC]
    bv_omega
  have umem : u.mem = s.mem := by
    simp [u, a, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState]
  have urun : u.status = .Running := by
    simpa [u, a, program, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, State.setPState] using running
  have f2 : (program base).fetchMem u.mem u.pc = some b := by
    rw [upc, umem]
    simpa only [db] using fetch_image loaded (30 : Site)
  constructor
  · exact .next running (pc ▸ stop29) f1 (.next urun (upc ▸ stop30) f2 (.done _))
  · exact compare_select s base

/-- The occupied-slot path reads the oldest marker and retains the first
minimum under unsigned comparison. -/
theorem scan_oldest_step {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (28 : Site)) (outside : s.pc ≠ stop)
    (stop29 : sitePC base (29 : Site) ≠ stop)
    (stop30 : sitePC base (30 : Site) ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 25) + 64#64) 8 = true) :
    let marker := s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)
    let u := writeAt s 10 marker (s.pc + 4#64)
    let a : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0
    let b : Instr := .condSelect .W64 .CSEL (.gpr 25) (.gpr 23) (.gpr 25) .CC
    let v := (program base).evalInst a u
    let t := (program base).evalInst b v
    Replay base stop s [⟨s.pc, some (s.readReg64 (.gpr 25) + 64#64, 8), none⟩,
      observe u a, observe v b] t ∧
      t.readReg64 (.gpr 25) =
        if (s.readReg64 (.gpr 9)).toNat < marker.toNat
          then s.readReg64 (.gpr 23) else s.readReg64 (.gpr 25) := by
  dsimp only
  let marker := s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)
  let u := writeAt s 10 marker (s.pc + 4#64)
  have umem : u.mem = s.mem := rfl
  have urun : u.status = .Running := running
  have upc : u.pc = sitePC base (29 : Site) := by
    change s.pc + 4#64 = _
    rw [pc]
    simp only [sitePC]
    bv_omega
  have first := scan_oldest_load loaded running pc outside readable
  have second := compare_select_replay (umem ▸ loaded) urun upc stop29 stop30
  have x9 : u.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) := write_other s 10 9 marker (s.pc+4#64) (by decide)
  have x10 : u.readReg64 (.gpr 10) = marker := write_same s 10 marker (s.pc+4#64) (by decide)
  have x23 : u.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := write_other s 10 23 marker (s.pc+4#64) (by decide)
  have x25 : u.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) := write_other s 10 25 marker (s.pc+4#64) (by decide)
  constructor
  · exact first.append second.1
  · simpa only [x9, x10, x23, x25] using second.2

/-- The oldest-marker comparison preserves memory and the scan cursor. -/
theorem oldest_post (s : State) (base : Address) :
    let marker := s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)
    let u := writeAt s 10 marker (s.pc + 4#64)
    let a : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0
    let b : Instr := .condSelect .W64 .CSEL (.gpr 25) (.gpr 23) (.gpr 25) .CC
    let t := (program base).evalInst b ((program base).evalInst a u)
    t.pc = s.pc + 12#64 ∧ t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, execCondSelect,
    ConditionHolds, writeAt, State.setPC, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, State.setPState, RegFile.read, RegFile.write]
  bv_omega

theorem oldest_preserves (s : State) (base : Address) (r : BitVec 5)
    (not10 : r ≠ 10#5) (not25 : r ≠ 25#5) :
    let marker := s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)
    let u := writeAt s 10 marker (s.pc + 4#64)
    let a : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0
    let b : Instr := .condSelect .W64 .CSEL (.gpr 25) (.gpr 23) (.gpr 25) .CC
    ((program base).evalInst b ((program base).evalInst a u)).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, execCondSelect,
    ConditionHolds, writeAt, State.setPC, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, State.setPState, RegFile.read, RegFile.write,
    not10, not25]

theorem oldest_sp (s : State) (base : Address) :
    let marker := s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)
    let u := writeAt s 10 marker (s.pc + 4#64)
    let a : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0
    let b : Instr := .condSelect .W64 .CSEL (.gpr 25) (.gpr 23) (.gpr 25) .CC
    ((program base).evalInst b ((program base).evalInst a u)).sp = s.sp := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, execCondSelect,
    ConditionHolds, writeAt, State.setPC, State.writeReg, State.writeReg64,
    State.advancePC, State.setPState]

/-- The loop's address and count advance before the back edge. -/
private theorem subtract_exact (a b : Address) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have aa := a.isLt
  have bb := b.isLt
  omega

theorem advance_values (s : State) (base : Address) :
    let p := Program.ofWords base []
    let u := p.evalInst (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 112 false) s
    let t := p.evalInst (.addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 1 false) u
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) + 112#64 ∧
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) - 1#64 ∧
    t.pstate.z = (s.readReg64 (.gpr 24) == 1#64) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write]
  constructor
  · exact Discv5.Model.Closer.ARM64.add_exact _ _
  constructor
  · exact subtract_exact _ 1#64
  · change (compareFlags (s.regs.regs 24#5) 1#64).z = _
    rw [Discv5.Model.Closer.ARM64.compare_zero]
    apply Bool.eq_iff_iff.mpr
    simp

theorem advance_keeps_oldest (s : State) (base : Address) :
    let p := Program.ofWords base []
    let u := p.evalInst (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 112 false) s
    let t := p.evalInst (.addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 1 false) u
    t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write]

theorem advance_frame (s : State) (base dest : Address) :
    let p := Program.ofWords base []
    let u := p.evalInst (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 112 false) s
    let t := p.evalInst (.addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 1 false) u
    (t.setPC dest).mem = s.mem ∧ (t.setPC dest).status = s.status := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState]

theorem advance_preserves (s : State) (base dest : Address) (r : BitVec 5)
    (not23 : r ≠ 23#5) (not24 : r ≠ 24#5) :
    let p := Program.ofWords base []
    let u := p.evalInst (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 112 false) s
    let t := p.evalInst (.addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 1 false) u
    (t.setPC dest).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write, not23, not24]

theorem advance_sp (s : State) (base dest : Address) :
    let p := Program.ofWords base []
    let u := p.evalInst (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 112 false) s
    let t := p.evalInst (.addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 1 false) u
    (t.setPC dest).sp = s.sp := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState]

/-- Fetched slot advance and count decrement. -/
theorem advance_replay {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (31 : Site))
    (stop31 : sitePC base (31 : Site) ≠ stop)
    (stop32 : sitePC base (32 : Site) ≠ stop) :
    let a : Instr := .addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 112 false
    let b : Instr := .addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 1 false
    let u := (program base).evalInst a s
    let t := (program base).evalInst b u
    Replay base stop s [observe s a, observe u b] t ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) + 112#64 ∧
      t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) - 1#64 ∧
      t.pstate.z = (s.readReg64 (.gpr 24) == 1#64) := by
  dsimp only
  let a : Instr := .addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 112 false
  let b : Instr := .addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 1 false
  let u := (program base).evalInst a s
  have da : instructions[31]! = a := by decide +kernel
  have db : instructions[32]! = b := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by
    rw [pc]
    simpa only [da] using fetch_image loaded (31 : Site)
  have upc : u.pc = sitePC base (32 : Site) := by
    simp [u, a, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.advancePC, State.writeReg, State.writeReg64, pc, sitePC]
    bv_omega
  have umem : u.mem = s.mem := by
    simp [u, a, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.advancePC, State.writeReg, State.writeReg64]
  have urun : u.status = .Running := by
    simpa [u, a, program, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, State.setPState] using running
  have f2 : (program base).fetchMem u.mem u.pc = some b := by
    rw [upc, umem]
    simpa only [db] using fetch_image loaded (32 : Site)
  constructor
  · exact .next running (pc ▸ stop31) f1 (.next urun (upc ▸ stop32) f2 (.done _))
  · exact advance_values s base

/-- The loop back edge is taken precisely while the decrement is nonzero. -/
theorem advance_branch {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (33 : Site)) (outside : s.pc ≠ stop) :
    Replay base stop s [⟨s.pc, none, none⟩]
      (s.setPC (if s.pstate.z then sitePC base (34 : Site) else sitePC base (26 : Site))) := by
  let i : Instr := .bCond .NE (-28)
  have code : instructions[33]! = i := by decide +kernel
  have fetched : (program base).fetchMem s.mem s.pc = some i := by
    rw [pc]
    simpa only [code] using fetch_image loaded (33 : Site)
  have effect : (program base).evalInst i s =
      s.setPC (if s.pstate.z then sitePC base (34 : Site) else sitePC base (26 : Site)) := by
    change (if !s.pstate.z then s.setPC (s.pc + (-28#64)) else s.setPC (s.pc + 4#64)) = _
    have back : sitePC base (33 : Site) + (-28#64) = sitePC base (26 : Site) := by
      simp only [sitePC]
      bv_omega
    have next : sitePC base (33 : Site) + 4#64 = sitePC base (34 : Site) := by
      simp only [sitePC]
      bv_omega
    cases h : s.pstate.z with
    | false => simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rw [pc, back]
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [pc, next]
  have observed : observe s i = ⟨s.pc, none, none⟩ := rfl
  rw [← observed, ← effect]
  exact .next running outside fetched (.done _)

/-- Complete fetched loop advance and branch, with its arithmetic effects. -/
theorem advance_step {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (31 : Site))
    (stop31 : sitePC base (31 : Site) ≠ stop)
    (stop32 : sitePC base (32 : Site) ≠ stop)
    (stop33 : sitePC base (33 : Site) ≠ stop) :
    let a : Instr := .addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 112 false
    let b : Instr := .addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 1 false
    let u := (program base).evalInst a s
    let v := (program base).evalInst b u
    let dest := if s.readReg64 (.gpr 24) = 1#64 then sitePC base (34 : Site) else sitePC base (26 : Site)
    Replay base stop s [observe s a, observe u b, ⟨sitePC base (33 : Site), none, none⟩] (v.setPC dest) ∧
      (v.setPC dest).readReg64 (.gpr 23) = s.readReg64 (.gpr 23) + 112#64 ∧
      (v.setPC dest).readReg64 (.gpr 24) = s.readReg64 (.gpr 24) - 1#64 := by
  dsimp only
  let a : Instr := .addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 112 false
  let b : Instr := .addSubImm .W64 .SUBS (.gpr 24) (.gpr 24) 1 false
  let u := (program base).evalInst a s
  let v := (program base).evalInst b u
  have vpc : v.pc = sitePC base (33 : Site) := by
    simp [v, u, a, b, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState, pc, sitePC]
    bv_omega
  have vmem : v.mem = s.mem := by
    simp [v, u, a, b, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState]
  have vrun : v.status = .Running := by
    simpa [v, u, a, b, program, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, State.setPState] using running
  have first := advance_replay loaded running pc stop31 stop32
  have second := advance_branch (vmem ▸ loaded) vrun vpc (vpc ▸ stop33)
  have vals := first.2
  rw [vals.2.2, vpc] at second
  have cond : (if (s.readReg64 (.gpr 24) == 1#64) then sitePC base (34 : Site) else sitePC base (26 : Site)) =
      (if s.readReg64 (.gpr 24) = 1#64 then sitePC base (34 : Site) else sitePC base (26 : Site)) := by
    split <;> simp_all
  rw [cond] at second
  refine ⟨first.1.append second, ?_, ?_⟩
  · simpa [State.setPC] using vals.1
  · simpa [State.setPC] using vals.2.1

/-- One occupied iteration from the oldest-marker read through the loop
branch. The selected-pointer value is the strict unsigned minimum update. -/
theorem occupied_iteration {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (28 : Site)) (outside : s.pc ≠ stop)
    (stop29 : sitePC base (29 : Site) ≠ stop) (stop30 : sitePC base (30 : Site) ≠ stop)
    (stop31 : sitePC base (31 : Site) ≠ stop) (stop32 : sitePC base (32 : Site) ≠ stop)
    (stop33 : sitePC base (33 : Site) ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 25) + 64#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧
      t.pc = (if s.readReg64 (.gpr 24) = 1#64 then sitePC base (34 : Site) else sitePC base (26 : Site)) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) + 112#64 ∧
      t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) - 1#64 ∧
      t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 (.gpr 25) = (
        if (s.readReg64 (.gpr 9)).toNat < (s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)).toNat
          then s.readReg64 (.gpr 23) else s.readReg64 (.gpr 25)) ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let marker := s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)
  let u := writeAt s 10 marker (s.pc + 4#64)
  let a : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0
  let b : Instr := .condSelect .W64 .CSEL (.gpr 25) (.gpr 23) (.gpr 25) .CC
  let after := (program base).evalInst b ((program base).evalInst a u)
  have props := oldest_post s base
  have apc : after.pc = sitePC base (31 : Site) := by
    rw [props.1, pc]
    simp only [sitePC]
    bv_omega
  have amem : after.mem = s.mem := (oldest_post s base).2.1
  have arun : after.status = .Running := ((oldest_post s base).2.2.1).trans running
  have ax23 : after.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := (oldest_post s base).2.2.2.1
  have ax24 : after.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := (oldest_post s base).2.2.2.2
  have first := scan_oldest_step loaded running pc outside stop29 stop30 readable
  have second := advance_step (amem ▸ loaded) arun apc stop31 stop32 stop33
  have kept := advance_keeps_oldest after base
  rw [ax23, ax24] at second
  refine ⟨_, _, first.1.append second.1, ?_, second.2.1, second.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.setPC]
  · exact (advance_frame after base _).1.trans amem
  · exact (advance_frame after base _).2.trans (oldest_post s base).2.2.1
  · simpa [State.setPC] using kept.trans first.2
  · exact (advance_sp after base _).trans (oldest_sp s base)
  · intro r nr10 nr23 nr24 nr25
    exact (advance_preserves after base _ r nr23 nr24).trans (oldest_preserves s base r nr10 nr25)

/-- One full occupied scan iteration, beginning with the current marker. -/
theorem scan_occupied_iteration {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (26 : Site)) (outside : s.pc ≠ stop)
    (stop27 : sitePC base (27 : Site) ≠ stop) (stop28 : sitePC base (28 : Site) ≠ stop)
    (stop29 : sitePC base (29 : Site) ≠ stop) (stop30 : sitePC base (30 : Site) ≠ stop)
    (stop31 : sitePC base (31 : Site) ≠ stop) (stop32 : sitePC base (32 : Site) ≠ stop)
    (stop33 : sitePC base (33 : Site) ≠ stop)
    (currentReadable : s.mem.canRead (s.readReg64 (.gpr 23) + 64#64) 8 = true)
    (oldestReadable : s.mem.canRead (s.readReg64 (.gpr 25) + 64#64) 8 = true)
    (occupied : s.mem.read64 (s.readReg64 (.gpr 23) + 64#64) ≠ 0#64) :
    ∃ trace t, Replay base stop s trace t ∧
      t.pc = (if s.readReg64 (.gpr 24) = 1#64 then sitePC base (34 : Site) else sitePC base (26 : Site)) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) + 112#64 ∧
      t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) - 1#64 ∧
      t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 (.gpr 25) = (
        if (s.mem.read64 (s.readReg64 (.gpr 23) + 64#64)).toNat <
            (s.mem.read64 (s.readReg64 (.gpr 25) + 64#64)).toNat
          then s.readReg64 (.gpr 23) else s.readReg64 (.gpr 25)) ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let marker := s.mem.read64 (s.readReg64 (.gpr 23) + 64#64)
  let q := (writeAt s 9 marker (s.pc + 4#64)).setPC (sitePC base (28 : Site))
  have qpc : q.pc = sitePC base (28 : Site) := rfl
  have qmem : q.mem = s.mem := rfl
  have qrun : q.status = .Running := running
  have q9 : q.readReg64 (.gpr 9) = marker := write_same s 9 marker (s.pc+4#64) (by decide)
  have q23 : q.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := write_other s 9 23 marker (s.pc+4#64) (by decide)
  have q24 : q.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := write_other s 9 24 marker (s.pc+4#64) (by decide)
  have q25 : q.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) := write_other s 9 25 marker (s.pc+4#64) (by decide)
  have first := scan_probe loaded running pc outside stop27 currentReadable
  simp only [occupied, ↓reduceIte] at first
  have qr : q.mem.canRead (q.readReg64 (.gpr 25) + 64#64) 8 = true := by
    rw [qmem, q25]; exact oldestReadable
  obtain ⟨trace, t, run, tpc, t23, t24, tm, ts, t25, tsp, kept⟩ :=
    occupied_iteration (qmem ▸ loaded) qrun qpc (qpc ▸ stop28) stop29 stop30 stop31 stop32 stop33 qr
  refine ⟨_, t, first.append run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [q24] using tpc
  · simpa only [q23] using t23
  · simpa only [q24] using t24
  · exact tm.trans qmem
  · exact ts
  · simpa only [q9, q23, q25, qmem] using t25
  · exact tsp
  · intro r nr9 nr10 nr23 nr24 nr25
    exact (kept r nr10 nr23 nr24 nr25).trans (write_other s 9 r marker (s.pc+4#64) nr9)

/-- A free slot exits the scan with the current slot pointer unchanged. -/
theorem scan_free_iteration {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (26 : Site)) (outside : s.pc ≠ stop)
    (stop27 : sitePC base (27 : Site) ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 23) + 64#64) 8 = true)
    (free : s.mem.read64 (s.readReg64 (.gpr 23) + 64#64) = 0#64) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let t := (writeAt s 9 0 (s.pc + 4#64)).setPC (sitePC base (35 : Site))
  have run := scan_probe loaded running pc outside stop27 readable
  simp only [free, ↓reduceIte] at run
  refine ⟨_, t, run, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · exact write_other s 9 23 0 (s.pc+4#64) (by decide)
  · intro r nr
    exact write_other s 9 r 0 (s.pc+4#64) nr

/-- Exhaustion of all slots installs the tracked oldest pointer. -/
theorem scan_exhausted {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (34 : Site)) (outside : s.pc ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 25) ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 23#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let i : Instr := .logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 25) .LSL 0
  have code : instructions[34]! = i := by decide +kernel
  have fetched : (program base).fetchMem s.mem s.pc = some i := by
    rw [pc]
    simpa only [code] using fetch_image loaded (34 : Site)
  let t := writeAt s 23 (s.readReg64 (.gpr 25)) (sitePC base (35 : Site))
  have effect : (program base).evalInst i s = t := by
    have move := eval_move s 23 25 (by decide)
    change (program base).evalInst i s = writeAt s 23 (s.readReg64 (.gpr 25)) (sitePC base (35 : Site))
    rw [show (program base).evalInst i s = writeAt s 23 (s.readReg64 (.gpr 25)) (s.pc + 4#64) from move, pc]
    congr 1
    simp only [sitePC]
    bv_omega
  have run : Replay base stop s [observe s i] t := by
    rw [← effect]
    exact .next running outside fetched (.done _)
  refine ⟨_, t, run, rfl, write_same s 23 _ _ (by decide), rfl, rfl, rfl, ?_⟩
  intro r nr
  exact write_other s 23 r _ _ nr

def scanSlot (table : Address) (i : Nat) : Address := table + BitVec.ofNat 64 (112 * i)

def setupOps : List Instr :=
  [.moveWide .W64 .MOVZ (.gpr 10) 0xdb0 0,
   .moveWide .W64 .MOVK (.gpr 10) 3 16,
   .moveWide .W64 .MOVK (.gpr 10) 0 32,
   .moveWide .W64 .MOVK (.gpr 10) 0 48,
   .addSubShift .W64 .ADD (.gpr 23) (.gpr 9) (.gpr 10) .LSL 0,
   .logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 23) .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 24) 256 0]

theorem setup_decodes : ∀ i : Fin 7, instructions[19+i.val]! = setupOps[i.val]! := by
  decide +kernel

theorem setup_op_frame (base : Address) (s : State) (op : Instr) (member : op ∈ setupOps) :
    let t := (program base).evalInst op s
    t.pc = s.pc + 4#64 ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp := by
  simp only [setupOps, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h <;> subst op <;>
    simp [Program.evalInst, execInstWithSvc, execMoveWide, execAddSubShift, execLogicalShift, evalLogical,
      evalAddSub, State.advancePC, State.writeReg, State.writeReg64]

theorem setup_member : ∀ i : Fin 7, setupOps[i.val]! ∈ setupOps := by decide +kernel

def setupApply (base : Address) : Nat → Nat → State → State
  | _, 0, s => s
  | start, k+1, s => setupApply base (start+1) k ((program base).evalInst setupOps[start]! s)

theorem setup_split (base : Address) (k : Nat) : ∀ (start rest : Nat) (s : State),
    setupApply base start (k+rest) s = setupApply base (start+k) rest (setupApply base start k s) := by
  induction k with
  | zero => intro start rest s; simp only [Nat.zero_add, Nat.add_zero, setupApply]
  | succ k ih =>
      intro start rest s
      simp only [Nat.succ_add, setupApply]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (start+1) rest ((program base).evalInst setupOps[start]! s)

theorem setup_first_offset (base : Address) (s : State) :
    (setupApply base 0 1 s).readReg64 (.gpr 10) = 0xdb0#64 := by
  change ((program base).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 0xdb0 0) s).readReg64 (.gpr 10) = _
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.readReg64, State.writeReg64,
    State.writeReg, State.advancePC, RegFile.read, RegFile.write]

theorem setup_second_offset (base : Address) (s : State) (h : s.readReg64 (.gpr 10) = 0xdb0#64) :
    (setupApply base 1 1 s).readReg64 (.gpr 10) = 0x30db0#64 := by
  change ((program base).evalInst (.moveWide .W64 .MOVK (.gpr 10) 3 16) s).readReg64 (.gpr 10) = _
  change (writeAt s 10 ((s.readReg64 (.gpr 10) &&& (~~~(0xffff#64 <<< 16))) ||| (3#64 <<< 16)) (s.pc+4#64)).readReg64 (.gpr 10) = _
  rw [write_same s 10 _ _ (by decide), h]
  decide +kernel

theorem setup_third_offset (base : Address) (s : State) (h : s.readReg64 (.gpr 10) = 0x30db0#64) :
    (setupApply base 2 1 s).readReg64 (.gpr 10) = 0x30db0#64 := by
  change ((program base).evalInst (.moveWide .W64 .MOVK (.gpr 10) 0 32) s).readReg64 (.gpr 10) = _
  change (writeAt s 10 ((s.readReg64 (.gpr 10) &&& (~~~(0xffff#64 <<< 32))) ||| (0#64 <<< 32)) (s.pc+4#64)).readReg64 (.gpr 10) = _
  rw [write_same s 10 _ _ (by decide), h]
  decide +kernel

theorem setup_fourth_offset (base : Address) (s : State) (h : s.readReg64 (.gpr 10) = 0x30db0#64) :
    (setupApply base 3 1 s).readReg64 (.gpr 10) = 0x30db0#64 := by
  change ((program base).evalInst (.moveWide .W64 .MOVK (.gpr 10) 0 48) s).readReg64 (.gpr 10) = _
  change (writeAt s 10 ((s.readReg64 (.gpr 10) &&& (~~~(0xffff#64 <<< 48))) ||| (0#64 <<< 48)) (s.pc+4#64)).readReg64 (.gpr 10) = _
  rw [write_same s 10 _ _ (by decide), h]
  decide +kernel

theorem setup_offset (base : Address) (s : State) :
    (setupApply base 0 4 s).readReg64 (.gpr 10) = 0x30db0#64 := by
  rw [show setupApply base 0 4 s = setupApply base 1 3 (setupApply base 0 1 s) from setup_split base 1 0 3 s]
  rw [show setupApply base 1 3 (setupApply base 0 1 s) =
      setupApply base 2 2 (setupApply base 1 1 (setupApply base 0 1 s)) from
        setup_split base 1 1 2 (setupApply base 0 1 s)]
  rw [show setupApply base 2 2 (setupApply base 1 1 (setupApply base 0 1 s)) =
      setupApply base 3 1 (setupApply base 2 1 (setupApply base 1 1 (setupApply base 0 1 s))) from
        setup_split base 1 2 1 (setupApply base 1 1 (setupApply base 0 1 s))]
  exact setup_fourth_offset base _ (setup_third_offset base _ (setup_second_offset base _ (setup_first_offset base s)))

def setupOffsetOps : List Instr := setupOps.take 4

theorem setup_offset_member : ∀ i : Fin 4, setupOps[i.val]! ∈ setupOffsetOps := by decide +kernel

theorem setup_offset_op_preserves (base : Address) (s : State) (op : Instr)
    (member : op ∈ setupOffsetOps) (r : BitVec 5) (outside : r ≠ 10#5) :
    ((program base).evalInst op s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp only [setupOffsetOps, setupOps, List.take, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h <;> subst op <;>
    simp [Program.evalInst, execInstWithSvc, execMoveWide, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write, outside]

theorem setup_offset_preserves (base : Address) (s : State) (r : BitVec 5) (outside : r ≠ 10#5) :
    (setupApply base 0 4 s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let t1 := setupApply base 0 1 s
  let t2 := setupApply base 1 1 t1
  let t3 := setupApply base 2 1 t2
  have a : t1.readReg64 (.gpr r) = s.readReg64 (.gpr r) := setup_offset_op_preserves base s _ (setup_offset_member 0) r outside
  have b : t2.readReg64 (.gpr r) = t1.readReg64 (.gpr r) := setup_offset_op_preserves base t1 _ (setup_offset_member 1) r outside
  have c : t3.readReg64 (.gpr r) = t2.readReg64 (.gpr r) := setup_offset_op_preserves base t2 _ (setup_offset_member 2) r outside
  have d : (setupApply base 3 1 t3).readReg64 (.gpr r) = t3.readReg64 (.gpr r) := setup_offset_op_preserves base t3 _ (setup_offset_member 3) r outside
  rw [show setupApply base 0 4 s = setupApply base 1 3 t1 from setup_split base 1 0 3 s]
  rw [show setupApply base 1 3 t1 = setupApply base 2 2 t2 from setup_split base 1 1 2 t1]
  rw [show setupApply base 2 2 t2 = setupApply base 3 1 t3 from setup_split base 1 2 1 t2]
  exact d.trans (c.trans (b.trans a))

theorem setup_add (base : Address) (s : State) :
    setupApply base 4 1 s = writeAt s 23 (s.readReg64 (.gpr 9) + s.readReg64 (.gpr 10)) (s.pc+4#64) := by
  change execInstWithSvc noSyscalls (.addSubShift .W64 .ADD (.gpr 23) (.gpr 9) (.gpr 10) .LSL 0) s = _
  have flags : (evalAddSub .W64 .ADD (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 10)) none).2 = none := rfl
  simp only [execInstWithSvc, execAddSubShift, shiftVal, shift64, show (0 : Nat) % 64 = 0 from rfl,
    BitVec.shiftLeft_zero, State.readReg]
  rw [Discv5.Model.Closer.ARM64.add_exact, flags]
  rfl

theorem setup_oldest (base : Address) (s : State) :
    setupApply base 5 1 s = writeAt s 25 (s.readReg64 (.gpr 23)) (s.pc+4#64) :=
  eval_move s 25 23 (by decide)

theorem setup_count (base : Address) (s : State) :
    setupApply base 6 1 s = writeAt s 24 256 (s.pc+4#64) :=
  eval_constant s 24 256 (by decide)

/-- Concrete setup cursor and the frame needed by the scan invariant. -/
theorem setup_values (base : Address) (s : State) :
    let t := setupApply base 0 7 s
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 9) + 0x30db0#64 ∧
    t.readReg64 (.gpr 25) = s.readReg64 (.gpr 9) + 0x30db0#64 ∧
    t.readReg64 (.gpr 24) = 256#64 ∧
    ∀ r : BitVec 5, r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  dsimp only
  let t4 := setupApply base 0 4 s
  let t5 := writeAt t4 23 (t4.readReg64 (.gpr 9) + t4.readReg64 (.gpr 10)) (t4.pc+4#64)
  let t6 := writeAt t5 25 (t5.readReg64 (.gpr 23)) (t5.pc+4#64)
  let t7 := writeAt t6 24 256 (t6.pc+4#64)
  have full : setupApply base 0 7 s = t7 := by
    rw [show setupApply base 0 7 s = setupApply base 4 3 t4 from setup_split base 4 0 3 s]
    rw [show setupApply base 4 3 t4 = setupApply base 5 2 (setupApply base 4 1 t4) from setup_split base 1 4 2 t4]
    rw [setup_add]
    change setupApply base 5 2 t5 = t7
    rw [show setupApply base 5 2 t5 = setupApply base 6 1 (setupApply base 5 1 t5) from setup_split base 1 5 1 t5]
    rw [setup_oldest]
    change setupApply base 6 1 t6 = t7
    exact setup_count base t6
  have addr : t5.readReg64 (.gpr 23) = s.readReg64 (.gpr 9) + 0x30db0#64 := by
    rw [write_same t4 23 _ _ (by decide), setup_offset_preserves base s 9 (by decide), setup_offset]
  rw [full]
  refine ⟨?_, ?_, write_same t6 24 256 _ (by decide), ?_⟩
  · exact (write_other t6 24 23 256 _ (by decide)).trans
      ((write_other t5 25 23 _ _ (by decide)).trans addr)
  · exact (write_other t6 24 25 256 _ (by decide)).trans
      ((write_same t5 25 _ _ (by decide)).trans addr)
  · intro r nr10 nr23 nr24 nr25
    exact (write_other t6 24 r 256 _ nr24).trans
      ((write_other t5 25 r _ _ nr25).trans
      ((write_other t4 23 r _ _ nr23).trans (setup_offset_preserves base s r nr10)))

/-- Replay any contiguous prefix of the seven register-only setup operations. -/
theorem setup_run (k : Nat) : ∀ (start : Nat) {base stop : Address} {s : State}
    (bound : start+k ≤ 7), ImageLoaded base s.mem → s.status = .Running →
    s.pc = sitePC base ⟨19+start, by omega⟩ →
    (∀ i : Site, 19 ≤ i.val → i.val ≤ 25 → sitePC base i ≠ stop) →
    ∃ trace t, Replay base stop s trace t ∧
      t.pc = sitePC base ⟨19+start+k, by omega⟩ ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t = setupApply base start k s := by
  induction k with
  | zero =>
      intro start base stop s bound loaded running pc stops
      exact ⟨[], s, .done s, by simpa using pc, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
      intro start base stop s bound loaded running pc stops
      let i : Fin 7 := ⟨start, by omega⟩
      let site : Site := ⟨19+start, by omega⟩
      let next : Site := ⟨19+(start+1), by omega⟩
      let op := setupOps[i.val]!
      let u := (program base).evalInst op s
      have code : instructions[site.val]! = op := setup_decodes i
      have fetched : (program base).fetchMem s.mem s.pc = some op := by
        rw [pc]
        simpa only [code] using fetch_image loaded site
      have frame := setup_op_frame base s op (setup_member i)
      have upc : u.pc = sitePC base next := by
        rw [frame.1, pc]
        simp only [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 1
      have urun : u.status = .Running := frame.2.2.1.trans running
      have umem : u.mem = s.mem := frame.2.1
      have usp : u.sp = s.sp := frame.2.2.2
      obtain ⟨tail,t,rest,tpc,tm,ts,tsp,tstate⟩ := ih (start+1) (by omega) (umem ▸ loaded) urun upc stops
      have first : Replay base stop s [observe s op] u :=
        .next running (pc ▸ stops site (by change 19 ≤ 19+start; omega) (by change 19+start ≤ 25; omega)) fetched (.done _)
      refine ⟨observe s op :: tail,t,first.append rest,?_,tm.trans umem,ts.trans frame.2.2.1,tsp.trans usp,?_⟩
      · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tpc
      · exact tstate

/-- The find result either selects its existing slot or enters cache scanning. -/
theorem find_result_branch {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (16 : Site))
    (stop16 : sitePC base (16 : Site) ≠ stop) (stop17 : sitePC base (17 : Site) ≠ stop) :
    let u := writeAt s 23 (s.readReg64 .x0) (sitePC base (17 : Site))
    let dest := if s.readReg64 .x0 = 0#64 then sitePC base (18 : Site) else sitePC base (35 : Site)
    Replay base stop s [⟨sitePC base (16 : Site), none, none⟩, ⟨sitePC base (17 : Site), none, none⟩]
      (u.setPC dest) ∧
      (u.setPC dest).readReg64 (.gpr 23) = s.readReg64 .x0 ∧
      (u.setPC dest).mem = s.mem ∧ (u.setPC dest).sp = s.sp := by
  dsimp only
  let a : Instr := .logicalShift .W64 .ORR (.gpr 23) .xzr .x0 .LSL 0
  let b : Instr := .cbz .W64 true (.gpr 23) 72
  let u := writeAt s 23 (s.readReg64 .x0) (sitePC base (17 : Site))
  have da : instructions[16]! = a := by decide +kernel
  have db : instructions[17]! = b := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by
    rw [pc]
    simpa only [da] using fetch_image loaded (16 : Site)
  have edge : s.pc + 4#64 = sitePC base (17 : Site) := by
    rw [pc]; simp only [sitePC]; bv_omega
  have aeffect : (program base).evalInst a s = u := by
    have h := eval_move s 23 0 (by decide)
    change (program base).evalInst a s = writeAt s 23 (s.readReg64 .x0) (sitePC base (17 : Site))
    rw [show (program base).evalInst a s = writeAt s 23 (s.readReg64 .x0) (s.pc+4#64) from h, edge]
  have f2 : (program base).fetchMem u.mem u.pc = some b := by
    simpa only [u, writeAt, State.setPC, State.writeReg64] using fetch_image loaded (17 : Site)
  have value : u.readReg64 (.gpr 23) = s.readReg64 .x0 := write_same s 23 _ _ (by decide)
  have beffect : (program base).evalInst b u =
      u.setPC (if s.readReg64 .x0 = 0#64 then sitePC base (18 : Site) else sitePC base (35 : Site)) := by
    change (if (u.readReg64 (.gpr 23) == 0#64) != true then u.setPC (u.pc+72#64) else u.setPC (u.pc+4#64)) = _
    rw [value]
    have edge18 : u.pc+4#64 = sitePC base (18 : Site) := by
      change sitePC base (17 : Site)+4#64 = _
      simp only [sitePC]; bv_omega
    have edge35 : u.pc+72#64 = sitePC base (35 : Site) := by
      change sitePC base (17 : Site)+72#64 = _
      simp only [sitePC]; bv_omega
    by_cases z : s.readReg64 .x0 = 0#64
    · simp [z, edge18]
    · have nz : (s.readReg64 .x0 == 0#64) = false := beq_eq_false_iff_ne.mpr z
      simp [nz, z, edge35]
  have oa : observe s a = ⟨sitePC base (16 : Site), none, none⟩ := by
    change (⟨s.pc, none, none⟩ : Access) = _
    rw [pc]
  have ob : observe u b = ⟨sitePC base (17 : Site), none, none⟩ := rfl
  have urun : u.status = .Running := running
  have upc : u.pc = sitePC base (17 : Site) := rfl
  have first : Replay base stop s [⟨sitePC base (16 : Site),none,none⟩] u := by
    have h := Replay.next running (pc ▸ stop16) f1 (Replay.done ((program base).evalInst a s))
    simpa only [oa, aeffect] using h
  have second : Replay base stop u [⟨sitePC base (17 : Site),none,none⟩]
      (u.setPC (if s.readReg64 .x0 = 0#64 then sitePC base (18 : Site) else sitePC base (35 : Site))) := by
    have h := Replay.next urun (upc ▸ stop17) f2 (Replay.done ((program base).evalInst b u))
    simpa only [ob, beffect] using h
  exact ⟨first.append second, value, rfl, rfl⟩

private theorem scanSlot_next (table : Address) (i : Nat) :
    scanSlot table i + 112#64 = scanSlot table (i+1) := by
  unfold scanSlot
  rw [BitVec.add_assoc, show 112#64 = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add]
  congr 1

private theorem count_decrement (n : Nat) :
    BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem count_one (n : Nat) (bound : n+1 ≤ 256) :
    BitVec.ofNat 64 (n+1) = 1#64 ↔ n = 0 := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at e
    omega
  · rintro rfl
    rfl

/-- Bounded native loop, conditional on the established entry cursor and
slot loans. The chosen index is exactly the local cache policy. -/
theorem scan_loop (n : Nat) : ∀ {base stop table : Address} {s : State}
    (slots : Nat → Discv5.SessionFind.Slot) (index oldest : Nat),
    index + (n+1) ≤ 256 → oldest < 256 →
    ImageLoaded base s.mem → s.status = .Running → s.pc = sitePC base (26 : Site) →
    (∀ i : Site, 26 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop) →
    (∀ j < 256, s.mem.canRead (scanSlot table j + 64#64) 8 = true) →
    (∀ j < 256, s.mem.read64 (scanSlot table j + 64#64) = (slots j).marker) →
    s.readReg64 (.gpr 23) = scanSlot table index →
    s.readReg64 (.gpr 24) = BitVec.ofNat 64 (n+1) →
    s.readReg64 (.gpr 25) = scanSlot table oldest →
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = scanSlot table (chooseFreeOrOldest slots (n+1) index oldest) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction n with
  | zero =>
      intro base stop table s slots index oldest bound oldBound loaded running pc stops readable values r23 r24 r25
      have indexBound : index < 256 := by omega
      have currentRead : s.mem.canRead (s.readReg64 (.gpr 23)+64#64) 8 = true := by rw [r23]; exact readable index indexBound
      have oldestRead : s.mem.canRead (s.readReg64 (.gpr 25)+64#64) 8 = true := by rw [r25]; exact readable oldest oldBound
      have current : s.mem.read64 (s.readReg64 (.gpr 23)+64#64) = (slots index).marker := by rw [r23]; exact values index indexBound
      have previous : s.mem.read64 (s.readReg64 (.gpr 25)+64#64) = (slots oldest).marker := by rw [r25]; exact values oldest oldBound
      by_cases free : (slots index).marker = 0
      · obtain ⟨tr,t,run,tpc,t23,tm,ts,tsp,kept⟩ := scan_free_iteration loaded running pc (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide)) currentRead (current.trans free)
        refine ⟨tr,t,run,tpc,?_,tm,ts,tsp,?_⟩
        · simpa [chooseFreeOrOldest, free] using t23.trans r23
        · intro r nr9 _ _ _ _; exact kept r nr9
      · obtain ⟨tr,t,run,tpc,t23,t24,tm,ts,t25,tsp,kept⟩ := scan_occupied_iteration loaded running pc
          (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide))
          (stops 28 (by decide) (by decide)) (stops 29 (by decide) (by decide))
          (stops 30 (by decide) (by decide)) (stops 31 (by decide) (by decide))
          (stops 32 (by decide) (by decide)) (stops 33 (by decide) (by decide))
          currentRead oldestRead (by rw [current]; exact free)
        have exitPC : t.pc = sitePC base (34 : Site) := by
          rw [r24] at tpc
          exact tpc
        obtain ⟨last,u,tail,upc,u23,um,us,usp,ukept⟩ := scan_exhausted (tm ▸ loaded) (ts.trans running) exitPC (exitPC ▸ stops 34 (by decide) (by decide))
        refine ⟨tr ++ last,u,run.append tail,upc,?_,um.trans tm,us.trans ts,usp.trans tsp,?_⟩
        · rw [u23,t25,current,previous,r23,r25]
          simp only [chooseFreeOrOldest, beq_iff_eq, if_neg free]
          split <;> rfl
        · intro r nr9 nr10 nr23 nr24 nr25
          exact (ukept r nr23).trans (kept r nr9 nr10 nr23 nr24 nr25)
  | succ n ih =>
      intro base stop table s slots index oldest bound oldBound loaded running pc stops readable values r23 r24 r25
      have indexBound : index < 256 := by omega
      have currentRead : s.mem.canRead (s.readReg64 (.gpr 23)+64#64) 8 = true := by rw [r23]; exact readable index indexBound
      have oldestRead : s.mem.canRead (s.readReg64 (.gpr 25)+64#64) 8 = true := by rw [r25]; exact readable oldest oldBound
      have current : s.mem.read64 (s.readReg64 (.gpr 23)+64#64) = (slots index).marker := by rw [r23]; exact values index indexBound
      have previous : s.mem.read64 (s.readReg64 (.gpr 25)+64#64) = (slots oldest).marker := by rw [r25]; exact values oldest oldBound
      by_cases free : (slots index).marker = 0
      · obtain ⟨tr,t,run,tpc,t23,tm,ts,tsp,kept⟩ := scan_free_iteration loaded running pc (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide)) currentRead (current.trans free)
        refine ⟨tr,t,run,tpc,?_,tm,ts,tsp,?_⟩
        · simpa [chooseFreeOrOldest, free] using t23.trans r23
        · intro r nr9 _ _ _ _; exact kept r nr9
      · obtain ⟨tr,t,run,tpc,t23,t24,tm,ts,t25,tsp,kept⟩ := scan_occupied_iteration loaded running pc
          (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide))
          (stops 28 (by decide) (by decide)) (stops 29 (by decide) (by decide))
          (stops 30 (by decide) (by decide)) (stops 31 (by decide) (by decide))
          (stops 32 (by decide) (by decide)) (stops 33 (by decide) (by decide))
          currentRead oldestRead (by rw [current]; exact free)
        let next := if (slots index).marker.toNat < (slots oldest).marker.toNat then index else oldest
        have nextBound : next < 256 := by dsimp [next]; split <;> assumption
        have tpc' : t.pc = sitePC base (26 : Site) := by
          have ne : s.readReg64 (.gpr 24) ≠ 1#64 := by
            rw [r24]
            intro one
            have z := (count_one (n+1) (by omega)).mp one
            omega
          simpa only [if_neg ne] using tpc
        have tr23 : t.readReg64 (.gpr 23) = scanSlot table (index+1) := by rw [t23,r23,scanSlot_next]
        have tr24 : t.readReg64 (.gpr 24) = BitVec.ofNat 64 (n+1) := by rw [t24,r24,count_decrement]
        have tr25 : t.readReg64 (.gpr 25) = scanSlot table next := by
          rw [t25,current,previous,r23,r25]
          dsimp [next]
          split <;> rfl
        have tRead : ∀ j < 256, t.mem.canRead (scanSlot table j+64#64) 8 = true := by rw [tm]; exact readable
        have tValues : ∀ j < 256, t.mem.read64 (scanSlot table j+64#64) = (slots j).marker := by rw [tm]; exact values
        obtain ⟨tail,u,rest,upc,u23,um,us,usp,ukept⟩ := ih slots (index+1) next (by omega) nextBound (tm ▸ loaded) (ts.trans running) tpc' stops tRead tValues tr23 tr24 tr25
        refine ⟨tr ++ tail,u,run.append rest,upc,?_,um.trans tm,us.trans ts,usp.trans tsp,?_⟩
        · have reduction : chooseFreeOrOldest slots (n+1+1) index oldest =
              chooseFreeOrOldest slots (n+1) (index+1) next := by
            simp only [chooseFreeOrOldest, beq_iff_eq, if_neg free]
            rfl
          rw [reduction]
          exact u23
        · intro r nr9 nr10 nr23 nr24 nr25
          exact (ukept r nr9 nr10 nr23 nr24 nr25).trans (kept r nr9 nr10 nr23 nr24 nr25)

/-- The decoded setup and the complete bounded cache scan compose from site
19 to the install site, under the table's readable-marker loans. -/
theorem setup_and_scan {base stop : Address} {s : State}
    (slots : Nat → Discv5.SessionFind.Slot)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (19 : Site))
    (stops : ∀ i : Site, 19 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (readable : ∀ j < 256, s.mem.canRead (scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) 8 = true)
    (values : ∀ j < 256, s.mem.read64 (scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) = (slots j).marker) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) (chooseFreeOrOldest slots 256 0 0) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have setupStops : ∀ i : Site, 19 ≤ i.val → i.val ≤ 25 → sitePC base i ≠ stop := by
    intro i low high; exact stops i low (by omega)
  obtain ⟨head,u,first,upc,um,us,usp,ueq⟩ := setup_run 7 0 (by decide) loaded running pc setupStops
  have uv := setup_values base s
  rw [← ueq] at uv
  have table23 : u.readReg64 (.gpr 23) = scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) 0 := by
    simpa [scanSlot] using uv.1
  have table25 : u.readReg64 (.gpr 25) = scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) 0 := by
    simpa [scanSlot] using uv.2.1
  have count : u.readReg64 (.gpr 24) = BitVec.ofNat 64 (255+1) := uv.2.2.1
  have uread : ∀ j < 256, u.mem.canRead (scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) 8 = true := by
    rw [um]; exact readable
  have uvalues : ∀ j < 256, u.mem.read64 (scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) = (slots j).marker := by
    rw [um]; exact values
  have scanStops : ∀ i : Site, 26 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop := by
    intro i low high; exact stops i (by omega) high
  obtain ⟨tail,t,last,tpc,t23,tm,ts,tsp,kept⟩ := scan_loop 255 slots 0 0 (by decide) (by decide)
    (um ▸ loaded) (us.trans running) upc scanStops uread uvalues table23 count table25
  refine ⟨head ++ tail,t,first.append last,tpc,t23,tm.trans um,ts.trans us,tsp.trans usp,?_⟩
  intro r nr9 nr10 nr23 nr24 nr25
  exact (kept r nr9 nr10 nr23 nr24 nr25).trans (uv.2.2.2 r nr10 nr23 nr24 nr25)

/-- Missing-session scan from the scratch state-pointer load through the
reference-selected slot. -/
theorem missing_scan {base stop : Address} {s : State}
    (slots : Nat → Discv5.SessionFind.Slot)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (18 : Site))
    (stops : ∀ i : Site, 18 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (scratchRead : s.mem.canRead (s.readReg64 (.gpr 28) + 8#64) 8 = true)
    (readable : ∀ j < 256, s.mem.canRead (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) j + 64#64) 8 = true)
    (values : ∀ j < 256, s.mem.read64 (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) j + 64#64) = (slots j).marker) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) (chooseFreeOrOldest slots 256 0 0) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let state := s.mem.read64 (s.readReg64 (.gpr 28)+8#64)
  let u := writeAt s 9 state (s.pc+4#64)
  have upc : u.pc = sitePC base (19 : Site) := by
    change s.pc+4#64 = _
    rw [pc]; simp only [sitePC]; bv_omega
  have um : u.mem = s.mem := rfl
  have us : u.status = .Running := running
  have u9 : u.readReg64 (.gpr 9) = state := write_same s 9 _ _ (by decide)
  have first := scan_state_load loaded running pc (pc ▸ stops 18 (by decide) (by decide)) scratchRead
  have scanStops : ∀ i : Site, 19 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop := by
    intro i low high; exact stops i (by omega) high
  have uread : ∀ j < 256, u.mem.canRead (scanSlot (u.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) 8 = true := by
    rw [um,u9]; exact readable
  have uvalues : ∀ j < 256, u.mem.read64 (scanSlot (u.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) = (slots j).marker := by
    rw [um,u9]; exact values
  obtain ⟨tail,t,last,tpc,t23,tm,ts,tsp,kept⟩ := setup_and_scan slots (um ▸ loaded) us upc scanStops uread uvalues
  refine ⟨_,t,first.append last,tpc,?_,tm.trans um,ts,tsp,?_⟩
  · simpa only [u9] using t23
  · intro r nr9 nr10 nr23 nr24 nr25
    exact (kept r nr9 nr10 nr23 nr24 nr25).trans (write_other s 9 r state (s.pc+4#64) nr9)

/-- Selection after the checked find return, including the existing-session
and missing-session paths. Scan loans are required only when find returned zero. -/
theorem select_after_find {base stop : Address} {s : State}
    (slots : Nat → Discv5.SessionFind.Slot)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (16 : Site))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (scratchRead : s.readReg64 .x0 = 0#64 → s.mem.canRead (s.readReg64 (.gpr 28) + 8#64) 8 = true)
    (readable : s.readReg64 .x0 = 0#64 → ∀ j < 256, s.mem.canRead (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) j + 64#64) 8 = true)
    (values : s.readReg64 .x0 = 0#64 → ∀ j < 256, s.mem.read64 (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) j + 64#64) = (slots j).marker) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = (if s.readReg64 .x0 = 0#64 then
        scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) (chooseFreeOrOldest slots 256 0 0)
        else s.readReg64 .x0) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let initial := writeAt s 23 (s.readReg64 .x0) (sitePC base (17 : Site))
  let dest := if s.readReg64 .x0 = 0#64 then sitePC base (18 : Site) else sitePC base (35 : Site)
  let u := initial.setPC dest
  have first := find_result_branch loaded running pc (stops 16 (by decide) (by decide)) (stops 17 (by decide) (by decide))
  have um : u.mem = s.mem := rfl
  have us : u.status = s.status := rfl
  have usp : u.sp = s.sp := rfl
  have u28 : u.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := write_other s 23 28 _ _ (by decide)
  by_cases missing : s.readReg64 .x0 = 0#64
  · have upc : u.pc = sitePC base (18 : Site) := by simp [u, dest, State.setPC, missing]
    have scanStops : ∀ i : Site, 18 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop := by
      intro i low high; exact stops i (by omega) high
    have sr : u.mem.canRead (u.readReg64 (.gpr 28)+8#64) 8 = true := by rw [um,u28]; exact scratchRead missing
    have rd : ∀ j < 256, u.mem.canRead (scanSlot (u.mem.read64 (u.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) 8 = true := by
      rw [um,u28]; exact readable missing
    have vs : ∀ j < 256, u.mem.read64 (scanSlot (u.mem.read64 (u.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) = (slots j).marker := by
      rw [um,u28]; exact values missing
    obtain ⟨tail,t,run,tpc,t23,tm,ts,tsp,kept⟩ := missing_scan slots (um ▸ loaded) (us.trans running) upc scanStops sr rd vs
    refine ⟨_,t,first.1.append run,tpc,?_,tm.trans um,ts.trans us,tsp.trans usp,?_⟩
    · simpa only [if_pos missing,um,u28] using t23
    · intro r nr9 nr10 nr23 nr24 nr25
      exact (kept r nr9 nr10 nr23 nr24 nr25).trans (write_other s 23 r _ _ nr23)
  · refine ⟨_,u,first.1,?_,?_,um,us,usp,?_⟩
    · simp [u, dest, State.setPC, missing]
    · simpa only [if_neg missing] using first.2.1
    · intro r _ _ nr23 _ _
      exact write_other s 23 r _ _ nr23

end Discv5.SessionPut.ARM64
