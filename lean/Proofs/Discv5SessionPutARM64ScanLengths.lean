import Proofs.Discv5SessionPutARM64Selection
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_load64 eval_move eval_constant write_same write_other)
set_option maxHeartbeats 1000000

theorem occupied_iteration_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (28 : Site)) (outside : s.pc ≠ stop)
    (stop29 : sitePC base (29 : Site) ≠ stop) (stop30 : sitePC base (30 : Site) ≠ stop)
    (stop31 : sitePC base (31 : Site) ≠ stop) (stop32 : sitePC base (32 : Site) ≠ stop)
    (stop33 : sitePC base (33 : Site) ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 25) + 64#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ trace.length = 6 ∧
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
  refine ⟨_, _, first.1.append second.1, by simp, ?_, second.2.1, second.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.setPC]
  · exact (advance_frame after base _).1.trans amem
  · exact (advance_frame after base _).2.trans (oldest_post s base).2.2.1
  · simpa [State.setPC] using kept.trans first.2
  · exact (advance_sp after base _).trans (oldest_sp s base)
  · intro r nr10 nr23 nr24 nr25
    exact (advance_preserves after base _ r nr23 nr24).trans (oldest_preserves s base r nr10 nr25)

theorem scan_occupied_iteration_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (26 : Site)) (outside : s.pc ≠ stop)
    (stop27 : sitePC base (27 : Site) ≠ stop) (stop28 : sitePC base (28 : Site) ≠ stop)
    (stop29 : sitePC base (29 : Site) ≠ stop) (stop30 : sitePC base (30 : Site) ≠ stop)
    (stop31 : sitePC base (31 : Site) ≠ stop) (stop32 : sitePC base (32 : Site) ≠ stop)
    (stop33 : sitePC base (33 : Site) ≠ stop)
    (currentReadable : s.mem.canRead (s.readReg64 (.gpr 23) + 64#64) 8 = true)
    (oldestReadable : s.mem.canRead (s.readReg64 (.gpr 25) + 64#64) 8 = true)
    (occupied : s.mem.read64 (s.readReg64 (.gpr 23) + 64#64) ≠ 0#64) :
    ∃ trace t, Replay base stop s trace t ∧ trace.length = 8 ∧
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
  obtain ⟨trace, t, run, length, tpc, t23, t24, tm, ts, t25, tsp, kept⟩ :=
    occupied_iteration_length (qmem ▸ loaded) qrun qpc (qpc ▸ stop28) stop29 stop30 stop31 stop32 stop33 qr
  refine ⟨_, t, first.append run, by simpa using length, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [q24] using tpc
  · simpa only [q23] using t23
  · simpa only [q24] using t24
  · exact tm.trans qmem
  · exact ts
  · simpa only [q9, q23, q25, qmem] using t25
  · exact tsp
  · intro r nr9 nr10 nr23 nr24 nr25
    exact (kept r nr10 nr23 nr24 nr25).trans (write_other s 9 r marker (s.pc+4#64) nr9)

theorem scan_free_iteration_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (26 : Site)) (outside : s.pc ≠ stop)
    (stop27 : sitePC base (27 : Site) ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 23) + 64#64) 8 = true)
    (free : s.mem.read64 (s.readReg64 (.gpr 23) + 64#64) = 0#64) :
    ∃ trace t, Replay base stop s trace t ∧ trace.length = 2 ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let t := (writeAt s 9 0 (s.pc + 4#64)).setPC (sitePC base (35 : Site))
  have run := scan_probe loaded running pc outside stop27 readable
  simp only [free, ↓reduceIte] at run
  refine ⟨_, t, run, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · exact write_other s 9 23 0 (s.pc+4#64) (by decide)
  · intro r nr
    exact write_other s 9 r 0 (s.pc+4#64) nr

theorem scan_exhausted_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (34 : Site)) (outside : s.pc ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ trace.length = 1 ∧ t.pc = sitePC base (35 : Site) ∧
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
  refine ⟨_, t, run, rfl, rfl, write_same s 23 _ _ (by decide), rfl, rfl, rfl, ?_⟩
  intro r nr
  exact write_other s 23 r _ _ nr
end Discv5.SessionPut.ARM64
