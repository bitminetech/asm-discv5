import Proofs.Discv5SessionPutARM64ScanLengths
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_load64 eval_move eval_constant write_same write_other)
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem occupied_iteration_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (28 : Site)) (outside : s.pc ≠ stop)
    (stop29 : sitePC base (29 : Site) ≠ stop) (stop30 : sitePC base (30 : Site) ≠ stop)
    (stop31 : sitePC base (31 : Site) ≠ stop) (stop32 : sitePC base (32 : Site) ≠ stop)
    (stop33 : sitePC base (33 : Site) ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 25) + 64#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (28 : Site),some (s.readReg64 (.gpr 25)+64#64,8),none⟩,⟨sitePC base (29 : Site),none,none⟩,⟨sitePC base (30 : Site),none,none⟩,⟨sitePC base (31 : Site),none,none⟩,⟨sitePC base (32 : Site),none,none⟩,⟨sitePC base (33 : Site),none,none⟩] ∧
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
  refine ⟨_, _, first.1.append second.1, ?_, ?_, second.2.1, second.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,
      a,b,u,after,writeAt,program,Program.evalInst,execInstWithSvc,execAddSubShift,execCondSelect,
      execAddSubImm,evalAddSub,ConditionHolds,State.readReg,State.writeReg,State.readReg64,
      State.writeReg64,State.advancePC,State.setPC,State.setPState,RegFile.read,RegFile.write,pc,sitePC] <;> try bv_omega
  · simp [State.setPC]
  · exact (advance_frame after base _).1.trans amem
  · exact (advance_frame after base _).2.trans (oldest_post s base).2.2.1
  · simpa [State.setPC] using kept.trans first.2
  · exact (advance_sp after base _).trans (oldest_sp s base)
  · intro r nr10 nr23 nr24 nr25
    exact (advance_preserves after base _ r nr23 nr24).trans (oldest_preserves s base r nr10 nr25)


theorem scan_occupied_iteration_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (26 : Site)) (outside : s.pc ≠ stop)
    (stop27 : sitePC base (27 : Site) ≠ stop) (stop28 : sitePC base (28 : Site) ≠ stop)
    (stop29 : sitePC base (29 : Site) ≠ stop) (stop30 : sitePC base (30 : Site) ≠ stop)
    (stop31 : sitePC base (31 : Site) ≠ stop) (stop32 : sitePC base (32 : Site) ≠ stop)
    (stop33 : sitePC base (33 : Site) ≠ stop)
    (currentReadable : s.mem.canRead (s.readReg64 (.gpr 23) + 64#64) 8 = true)
    (oldestReadable : s.mem.canRead (s.readReg64 (.gpr 25) + 64#64) 8 = true)
    (occupied : s.mem.read64 (s.readReg64 (.gpr 23) + 64#64) ≠ 0#64) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (26 : Site),some (s.readReg64 (.gpr 23)+64#64,8),none⟩,⟨sitePC base (27 : Site),none,none⟩,⟨sitePC base (28 : Site),some (s.readReg64 (.gpr 25)+64#64,8),none⟩,⟨sitePC base (29 : Site),none,none⟩,⟨sitePC base (30 : Site),none,none⟩,⟨sitePC base (31 : Site),none,none⟩,⟨sitePC base (32 : Site),none,none⟩,⟨sitePC base (33 : Site),none,none⟩] ∧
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
  obtain ⟨trace, t, run, traceEq, tpc, t23, t24, tm, ts, t25, tsp, kept⟩ :=
    occupied_iteration_trace (qmem ▸ loaded) qrun qpc (qpc ▸ stop28) stop29 stop30 stop31 stop32 stop33 qr
  refine ⟨_, t, first.append run, by simp only [List.cons_append,List.nil_append,traceEq,pc,q25], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [q24] using tpc
  · simpa only [q23] using t23
  · simpa only [q24] using t24
  · exact tm.trans qmem
  · exact ts
  · simpa only [q9, q23, q25, qmem] using t25
  · exact tsp
  · intro r nr9 nr10 nr23 nr24 nr25
    exact (kept r nr10 nr23 nr24 nr25).trans (write_other s 9 r marker (s.pc+4#64) nr9)


theorem scan_free_iteration_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (26 : Site)) (outside : s.pc ≠ stop)
    (stop27 : sitePC base (27 : Site) ≠ stop)
    (readable : s.mem.canRead (s.readReg64 (.gpr 23) + 64#64) 8 = true)
    (free : s.mem.read64 (s.readReg64 (.gpr 23) + 64#64) = 0#64) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (26 : Site),some (s.readReg64 (.gpr 23)+64#64,8),none⟩,⟨sitePC base (27 : Site),none,none⟩] ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let t := (writeAt s 9 0 (s.pc + 4#64)).setPC (sitePC base (35 : Site))
  have run := scan_probe loaded running pc outside stop27 readable
  simp only [free, ↓reduceIte] at run
  refine ⟨_, t, run, by simp only [pc], rfl, ?_, rfl, rfl, rfl, ?_⟩
  · exact write_other s 9 23 0 (s.pc+4#64) (by decide)
  · intro r nr
    exact write_other s 9 r 0 (s.pc+4#64) nr


theorem scan_exhausted_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (34 : Site)) (outside : s.pc ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (34 : Site),none,none⟩] ∧ t.pc = sitePC base (35 : Site) ∧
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
  refine ⟨_, t, run, by simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,i,pc], rfl, write_same s 23 _ _ (by decide), rfl, rfl, rfl, ?_⟩
  intro r nr
  exact write_other s 23 r _ _ nr

def freeEvents (base table : Address) (index : Nat) : List Access :=
  [⟨sitePC base (26 : Site),some (scanSlot table index+64#64,8),none⟩,⟨sitePC base (27 : Site),none,none⟩]
def occupiedEvents (base table : Address) (index oldest : Nat) : List Access :=
  freeEvents base table index ++ [⟨sitePC base (28 : Site),some (scanSlot table oldest+64#64,8),none⟩,
    ⟨sitePC base (29 : Site),none,none⟩,⟨sitePC base (30 : Site),none,none⟩,⟨sitePC base (31 : Site),none,none⟩,
    ⟨sitePC base (32 : Site),none,none⟩,⟨sitePC base (33 : Site),none,none⟩]
def scanEvents (base table : Address) (slots : Nat → Discv5.SessionFind.Slot) : Nat → Nat → Nat → List Access
  | 0, index, oldest => if (slots index).marker = 0 then freeEvents base table index else
      occupiedEvents base table index oldest ++ [⟨sitePC base (34 : Site),none,none⟩]
  | n+1, index, oldest => if (slots index).marker = 0 then freeEvents base table index else
      occupiedEvents base table index oldest ++ scanEvents base table slots n (index+1)
        (if (slots index).marker.toNat < (slots oldest).marker.toNat then index else oldest)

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

theorem scan_loop_trace (n : Nat) : ∀ {base stop table : Address} {s : State}
    (slots : Nat → Discv5.SessionFind.Slot) (index oldest : Nat),
    index + (n+1) ≤ 256 → oldest < 256 →
    ImageLoaded base s.mem → s.status = .Running → s.pc = sitePC base (26 : Site) →
    (∀ i : Site, 26 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop) →
    (∀ j < 256, s.mem.canRead (scanSlot table j + 64#64) 8 = true) →
    (∀ j < 256, s.mem.read64 (scanSlot table j + 64#64) = (slots j).marker) →
    s.readReg64 (.gpr 23) = scanSlot table index →
    s.readReg64 (.gpr 24) = BitVec.ofNat 64 (n+1) →
    s.readReg64 (.gpr 25) = scanSlot table oldest →
    ∃ trace t, Replay base stop s trace t ∧ trace = scanEvents base table slots n index oldest ∧ t.pc = sitePC base (35 : Site) ∧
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
      · obtain ⟨tr,t,run,treq,tpc,t23,tm,ts,tsp,kept⟩ := scan_free_iteration_trace loaded running pc (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide)) currentRead (current.trans free)
        refine ⟨tr,t,run,?_,tpc,?_,tm,ts,tsp,?_⟩
        · simp only [scanEvents, if_pos free, treq, r23, freeEvents]
        · simpa [chooseFreeOrOldest, free] using t23.trans r23
        · intro r nr9 _ _ _ _; exact kept r nr9
      · obtain ⟨tr,t,run,treq,tpc,t23,t24,tm,ts,t25,tsp,kept⟩ := scan_occupied_iteration_trace loaded running pc
          (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide))
          (stops 28 (by decide) (by decide)) (stops 29 (by decide) (by decide))
          (stops 30 (by decide) (by decide)) (stops 31 (by decide) (by decide))
          (stops 32 (by decide) (by decide)) (stops 33 (by decide) (by decide))
          currentRead oldestRead (by rw [current]; exact free)
        have exitPC : t.pc = sitePC base (34 : Site) := by
          rw [r24] at tpc
          exact tpc
        obtain ⟨last,u,tail,lasteq,upc,u23,um,us,usp,ukept⟩ := scan_exhausted_trace (tm ▸ loaded) (ts.trans running) exitPC (exitPC ▸ stops 34 (by decide) (by decide))
        refine ⟨tr ++ last,u,run.append tail,?_,upc,?_,um.trans tm,us.trans ts,usp.trans tsp,?_⟩
        · simp only [scanEvents, if_neg free, treq, lasteq, r23, r25, occupiedEvents, freeEvents, List.cons_append, List.nil_append]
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
      · obtain ⟨tr,t,run,treq,tpc,t23,tm,ts,tsp,kept⟩ := scan_free_iteration_trace loaded running pc (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide)) currentRead (current.trans free)
        refine ⟨tr,t,run,?_,tpc,?_,tm,ts,tsp,?_⟩
        · simp only [scanEvents, if_pos free, treq, r23, freeEvents]
        · simpa [chooseFreeOrOldest, free] using t23.trans r23
        · intro r nr9 _ _ _ _; exact kept r nr9
      · obtain ⟨tr,t,run,treq,tpc,t23,t24,tm,ts,t25,tsp,kept⟩ := scan_occupied_iteration_trace loaded running pc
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
        obtain ⟨tail,u,rest,taileq,upc,u23,um,us,usp,ukept⟩ := ih slots (index+1) next (by omega) nextBound (tm ▸ loaded) (ts.trans running) tpc' stops tRead tValues tr23 tr24 tr25
        refine ⟨tr ++ tail,u,run.append rest,?_,upc,?_,um.trans tm,us.trans ts,usp.trans tsp,?_⟩
        · simp only [scanEvents, if_neg free, treq, taileq, r23, r25, next, occupiedEvents, freeEvents, List.cons_append, List.nil_append]
        · have reduction : chooseFreeOrOldest slots (n+1+1) index oldest =
              chooseFreeOrOldest slots (n+1) (index+1) next := by
            simp only [chooseFreeOrOldest, beq_iff_eq, if_neg free]
            rfl
          rw [reduction]
          exact u23
        · intro r nr9 nr10 nr23 nr24 nr25
          exact (ukept r nr9 nr10 nr23 nr24 nr25).trans (kept r nr9 nr10 nr23 nr24 nr25)


theorem scanEvents_marker_only (base table : Address) (a b : Nat → Discv5.SessionFind.Slot)
    (same : ∀ i, (a i).marker = (b i).marker) : ∀ (n index oldest : Nat),
    scanEvents base table a n index oldest = scanEvents base table b n index oldest := by
  intro n
  induction n with
  | zero =>
    intro index oldest
    simp only [scanEvents,same index]
  | succ n ih =>
    intro index oldest
    simp only [scanEvents,same index,same oldest]
    split
    · rfl
    · rw [ih]



theorem scanEvents_marker_only_bounded (base table : Address) (a b : Nat → Discv5.SessionFind.Slot)
    (same : ∀ i < 256, (a i).marker = (b i).marker) : ∀ (n index oldest : Nat),
    index + (n+1) ≤ 256 → oldest < 256 →
    scanEvents base table a n index oldest = scanEvents base table b n index oldest := by
  intro n
  induction n with
  | zero =>
    intro index oldest bound oldBound
    have h := same index (by omega)
    simp only [scanEvents,h]
  | succ n ih =>
    intro index oldest bound oldBound
    have h := same index (by omega)
    have old := same oldest oldBound
    simp only [scanEvents,h,old]
    split
    · rfl
    · rw [ih (index+1) _ (by omega) (by split <;> omega)]


theorem choose_marker_only_bounded (a b : Nat → Discv5.SessionFind.Slot)
    (same : ∀ i < 256, (a i).marker = (b i).marker) : ∀ (count index oldest : Nat),
    index + count ≤ 256 → oldest < 256 →
    chooseFreeOrOldest a count index oldest = chooseFreeOrOldest b count index oldest := by
  intro count
  induction count with
  | zero => intro index oldest bound oldBound; rfl
  | succ n ih =>
    intro index oldest bound oldBound
    have h := same index (by omega)
    have old := same oldest oldBound
    simp only [chooseFreeOrOldest,h,old]
    split
    · rfl
    · apply ih (index+1) _ (by omega)
      split <;> omega

structure ScanCursorReady (base stop table : Address) (s : State)
    (slots : Nat → Discv5.SessionFind.Slot) (n index oldest : Nat) : Prop where
  bound : index + (n+1) ≤ 256
  oldBound : oldest < 256
  loaded : ImageLoaded base s.mem
  running : s.status = .Running
  pc : s.pc = sitePC base (26 : Site)
  stops : ∀ i : Site, 26 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop
  readable : ∀ j < 256, s.mem.canRead (scanSlot table j+64#64) 8 = true
  values : ∀ j < 256, s.mem.read64 (scanSlot table j+64#64) = (slots j).marker
  current : s.readReg64 (.gpr 23) = scanSlot table index
  count : s.readReg64 (.gpr 24) = BitVec.ofNat 64 (n+1)
  oldest : s.readReg64 (.gpr 25) = scanSlot table oldest

theorem scan_loop_public_trace {base stop table : Address} {a b : State}
    {aslots bslots : Nat → Discv5.SessionFind.Slot} {n index oldest : Nat}
    (ha : ScanCursorReady base stop table a aslots n index oldest)
    (hb : ScanCursorReady base stop table b bslots n index oldest)
    (markers : ∀ i < 256, (aslots i).marker = (bslots i).marker) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (35 : Site) ∧ tb.pc = sitePC base (35 : Site) ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) := by
  obtain ⟨trace,ta,run,eq,tpc,ta23,_⟩ := scan_loop_trace n aslots index oldest ha.bound ha.oldBound
    ha.loaded ha.running ha.pc ha.stops ha.readable ha.values ha.current ha.count ha.oldest
  obtain ⟨other,tb,run2,eq2,upc,tb23,_⟩ := scan_loop_trace n bslots index oldest hb.bound hb.oldBound
    hb.loaded hb.running hb.pc hb.stops hb.readable hb.values hb.current hb.count hb.oldest
  have same : trace = other := eq.trans ((scanEvents_marker_only_bounded base table aslots bslots markers n index oldest ha.bound ha.oldBound).trans eq2.symm)
  refine ⟨trace,ta,tb,run,?_,tpc,upc,?_⟩
  · rw [same]; exact run2
  · rw [ta23,tb23,choose_marker_only_bounded aslots bslots markers (n+1) index oldest ha.bound ha.oldBound]

end Discv5.SessionPut.ARM64
