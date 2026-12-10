import Proofs.Discv5SessionPutX86_64ReadBounds
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem probe_run_wr {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (readable : ∀ j < 8, ReadRegion orig (s.regs.r14 + 64#64 + BitVec.ofNat 64 j))
    (code : LoopCode base stop) (cursor : Cursor base (20 : Site) s) :
    ∃ events, Replay base stop s events (probe s) ∧
      (probe s).regs = s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)) ∧
      (probe s).mem = s.mem ∧ (probe s).ms = none ∧
      ((probe s).rip = if s.mem.readSize .q (s.regs.r14 + 64#64) == 0#64
        then sitePC base (29 : Site) else sitePC base (23 : Site)) ∧
      (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  have a : s.rip + 4#64 = sitePC base (21 : Site) := by rw [cursor.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have b : s.rip + 4#64 + 3#64 = sitePC base (22 : Site) := by rw [cursor.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have c : s.rip + 4#64 + 3#64 + 2#64 + 20#64 = sitePC base (29 : Site) := by
    rw [cursor.here]; exact scan_exit_target base
  have ca : canonical (s.rip + 4#64 + 3#64 + 2#64 + 20#64) = true := by rw [c]; exact code.executable 29
  have effect : step ⟨.mov .q (.reg .rax) (.mem (relative .r14 64)), 4⟩ s =
      {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)), rip := s.rip + 4#64} := by
    rw [step_mov_reg_mem .q .rax _ cursor.live rfl]
    simp [relative, Ea.addr, Ea.offset, Value.writeView_q, Regs.get]
  have run := scan_free_probe cursor.loaded cursor.live cursor.here
    (by rw [cursor.here]; exact code.away 20) (by rw [a]; exact code.away 21)
    (by rw [b]; exact code.away 22) ca
  have frame := scan_free_probe_frame s cursor.live ca
  have rip := run.2
  rw [← effect] at rip
  rw [cursor.here, scan_exit_target, scan_occupied_target] at rip
  let mid : Cpu := {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)), rip := s.rip + 4#64}
  let test : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  let branch : Instr := ⟨.jcc .e 20, 2⟩
  refine ⟨[⟨s.rip, 4, some (s.regs.r14 + 64#64, 8), none⟩, observe mid test, observe (step test mid) branch], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [probe, effect] using run.1
  · exact frame.1
  · exact frame.2.1
  · exact frame.2.2
  · exact rip
  · simp [observe, test, branch]


  · intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · intro p n read j hj
      simp only [Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      exact readable j hj
    · simp [ReadBound, observe, test]
    · simp [ReadBound, observe, branch]

theorem compare_run_wr {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (readable : ∀ j < 8, ReadRegion orig (s.regs.rcx + 64#64 + BitVec.ofNat 64 j))
    (code : LoopCode base stop) (cursor : Cursor base (23 : Site) s) :
    ∃ events, Replay base stop s events (compare s) ∧
      (compare s).regs = s.regs.set .rcx (if s.regs.rax.toNat < (s.mem.readSize .q (s.regs.rcx + 64#64)).toNat
        then s.regs.r14 else s.regs.rcx) ∧
      (compare s).mem = s.mem ∧ (compare s).ms = none ∧ (compare s).rip = sitePC base (25 : Site) ∧
      (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  have a : s.rip + 4#64 = sitePC base (24 : Site) := by
    rw [cursor.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have run := scan_compare_replay cursor.loaded cursor.live cursor.here
    (by rw [cursor.here]; exact code.away 23) (by rw [a]; exact code.away 24)
  have frame := scan_compare_frame s cursor.live
  let cmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rcx 64)), 4⟩
  let cmov : Instr := ⟨.cmov .b .q .rcx (.reg .r14), 4⟩
  refine ⟨[observe s cmp, observe (step cmp s) cmov], run.1, frame.1, frame.2.1, frame.2.2.1, ?_, ?_, ?_⟩
  · have pc := frame.2.2.2
    rw [cursor.here, scan_after_compare] at pc
    exact pc
  · simp [observe, cmp, cmov]

  · intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · intro p n read j hj
      simp [observe, cmp, relative, Ea.addr, Ea.offset, Regs.get] at read
      obtain ⟨rfl, rfl⟩ := read
      exact readable j hj
    · simp [ReadBound, observe, cmov]

theorem advance_run_wr {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (25 : Site) s) :
    ∃ events, Replay base stop s events (advance s) ∧
      (advance s).regs = (s.regs.set .r14 (s.regs.r14 + 112#64)).set .rdx (s.regs.rdx - 1#64) ∧
      (advance s).mem = s.mem ∧ (advance s).ms = none ∧
      ((advance s).rip = if s.regs.rdx == 1#64 then sitePC base (28 : Site) else sitePC base (20 : Site)) ∧
      (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  have a : s.rip + 4#64 = sitePC base (26 : Site) := by
    rw [cursor.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have b : s.rip + 4#64 + 3#64 = sitePC base (27 : Site) := by
    rw [cursor.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have c : s.rip + 4#64 + 3#64 + 2#64 + (-26#64) = sitePC base (20 : Site) := by
    rw [cursor.here]; exact scan_repeat_target base
  have d : s.rip + 4#64 + 3#64 + 2#64 = sitePC base (28 : Site) := by
    rw [cursor.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have ca : canonical (s.rip + 4#64 + 3#64 + 2#64 + (-26#64)) = true := by rw [c]; exact code.executable 20
  have run := scan_advance cursor.loaded cursor.live cursor.here
    (by rw [cursor.here]; exact code.away 25) (by rw [a]; exact code.away 26)
    (by rw [b]; exact code.away 27) ca
  have frame := scan_advance_frame s cursor.live ca
  let add : Instr := ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩
  let dec : Instr := ⟨.un .dec .q (.reg .rdx), 3⟩
  let branch : Instr := ⟨.jcc .ne (-26), 2⟩
  refine ⟨[observe s add, observe (step add s) dec, observe (step dec (step add s)) branch],
    run.1, frame.1, frame.2.1, frame.2.2, ?_, ?_, ?_⟩
  · have pc := run.2.2.2
    rw [c, d] at pc
    exact pc
  · simp [observe, add, dec, branch]

  · simp [ReadBound, observe, add, dec, branch]


theorem free_round_wr {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (currentRead : ∀ j < 8, ReadRegion orig (s.regs.r14 + 64#64 + BitVec.ofNat 64 j))
    (code : LoopCode base stop) (cursor : Cursor base (20 : Site) s)
    (free : s.mem.readSize .q (s.regs.r14 + 64#64) = 0#64) :
    ∃ events, Replay base stop s events (probe s) ∧ Cursor base (29 : Site) (probe s) ∧
      (probe s).regs.r14 = s.regs.r14 ∧ (probe s).mem = s.mem ∧
      (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  obtain ⟨events, run, regs, mem, live, pc, noWrites, bounded⟩ := probe_run_wr currentRead code cursor
  refine ⟨events, run, ⟨?_, live, ?_⟩, ?_, mem, noWrites, bounded⟩
  · simpa [free] using pc
  · simpa [mem] using cursor.loaded
  · rw [regs]; simp [Regs.set]

theorem occupied_round_wr {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (currentRead : ∀ j < 8, ReadRegion orig (s.regs.r14 + 64#64 + BitVec.ofNat 64 j))
    (oldRead : ∀ j < 8, ReadRegion orig (s.regs.rcx + 64#64 + BitVec.ofNat 64 j))
    (code : LoopCode base stop) (cursor : Cursor base (20 : Site) s)
    (occupied : s.mem.readSize .q (s.regs.r14 + 64#64) ≠ 0#64) :
    ∃ events, Replay base stop s events (advance (compare (probe s))) ∧
      (advance (compare (probe s))).regs =
        (((s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64))).set .rcx
          (if (s.mem.readSize .q (s.regs.r14 + 64#64)).toNat <
            (s.mem.readSize .q (s.regs.rcx + 64#64)).toNat then s.regs.r14 else s.regs.rcx)).set
              .r14 (s.regs.r14 + 112#64)).set .rdx (s.regs.rdx - 1#64) ∧
      (advance (compare (probe s))).mem = s.mem ∧ (advance (compare (probe s))).ms = none ∧
      (advance (compare (probe s))).rip =
        (if s.regs.rdx == 1#64 then sitePC base (28 : Site) else sitePC base (20 : Site)) ∧
      (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  obtain ⟨a, runA, regsA, memA, liveA, pcA, writeA, readA⟩ := probe_run_wr currentRead code cursor
  have cursorA : Cursor base (23 : Site) (probe s) := by
    refine ⟨?_, liveA, ?_⟩
    · simpa [occupied] using pcA
    · simpa [memA] using cursor.loaded
  have cmpRead : ∀ j < 8, ReadRegion orig ((probe s).regs.rcx + 64#64 + BitVec.ofNat 64 j) := by
    simpa [regsA, Regs.set] using oldRead
  obtain ⟨b, runB, regsB, memB, liveB, pcB, writeB, readB⟩ := compare_run_wr cmpRead code cursorA
  have cursorB : Cursor base (25 : Site) (compare (probe s)) :=
    ⟨pcB, liveB, by simpa [memB] using cursorA.loaded⟩
  obtain ⟨c, runC, regsC, memC, liveC, pcC, writeC, readC⟩ := advance_run_wr code cursorB
  refine ⟨(a ++ b) ++ c, (runA.append runB).append runC, ?_, ?_, liveC, ?_, ?_, ?_⟩
  · rw [regsC, regsB, regsA, memA]
    simp [Regs.get, Regs.set]
  · rw [memC, memB, memA]
  · rw [regsB, regsA] at pcC
    simpa [Regs.set] using pcC

  · intro e member
    simp only [List.mem_append] at member
    rcases member with (a | b) | c
    · exact writeA e a
    · exact writeB e b
    · exact writeC e c

  · intro e member
    simp only [List.mem_append] at member
    rcases member with (a | b) | c
    · exact readA e a
    · exact readB e b
    · exact readC e c


theorem scan_loop_wr {base stop table : Address} (code : LoopCode base stop)
    {orig : Cpu} (markerRead : ∀ j < 256, ∀ k < 8, ReadRegion orig (slotAddress table j + 64#64 + BitVec.ofNat 64 k))
    (slots : Nat → Discv5.SessionFind.Slot) (remaining : Nat) :
    ∀ (index oldest : Nat) (s : Cpu),
      0 < remaining → index + remaining ≤ 256 → oldest < 256 →
      Cursor base (20 : Site) s →
      s.regs.r14 = slotAddress table index → s.regs.rcx = slotAddress table oldest →
      s.regs.rdx = BitVec.ofNat 64 remaining →
      (∀ j < 256, (slots j).marker = s.mem.readSize .q (slotAddress table j + 64#64)) →
      ∃ t events, Replay base stop s events t ∧ t.rip = sitePC base (29 : Site) ∧
        t.regs.r14 = slotAddress table (Discv5.SessionPut.chooseFreeOrOldest slots remaining index oldest) ∧
        t.mem = s.mem ∧ t.ms = none ∧ LoopKept s t ∧ t.flags.df = s.flags.df ∧
        (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  induction remaining with
  | zero => intro index oldest s positive; omega
  | succ n ih =>
    intro index oldest s positive bound oldBound cursor current old count mapped
    have idxBound : index < 256 := by omega
    have nBound : n < 256 := by omega
    have marker := mapped index idxBound
    rw [← current] at marker
    by_cases free : (slots index).marker = 0#64
    · have memFree : s.mem.readSize .q (s.regs.r14 + 64#64) = 0#64 := by rw [← marker]; exact free
      obtain ⟨events, run, finalCursor, result, memory, noWrites, bounded⟩ := free_round_wr (by simpa [current] using markerRead index idxBound) code cursor memFree
      refine ⟨probe s, events, run, finalCursor.here, ?_, memory, finalCursor.live, ?_, probe_df s cursor.live, noWrites, bounded⟩
      · simp [Discv5.SessionPut.chooseFreeOrOldest, free, result, current]
      · obtain ⟨_, _, regs, _, _, _⟩ := probe_run code cursor
        simp [LoopKept, regs, Regs.set]
    · have memOccupied : s.mem.readSize .q (s.regs.r14 + 64#64) ≠ 0#64 := by rw [← marker]; exact free
      obtain ⟨events, run, regs, memory, live, pc, noWrites, bounded⟩ := occupied_round_wr
        (by simpa [current] using markerRead index idxBound)
        (by simpa [old] using markerRead oldest oldBound) code cursor memOccupied
      obtain ⟨_, _, _, _, liveA, pcA⟩ := probe_run code cursor
      have cursorA : Cursor base (23 : Site) (probe s) :=
        ⟨by simpa [memOccupied] using pcA, liveA, by
          obtain ⟨_, _, _, mem, _, _⟩ := probe_run code cursor
          simpa [mem] using cursor.loaded⟩
      obtain ⟨_, _, _, _, liveB, _⟩ := compare_run code cursorA
      have direction : (advance (compare (probe s))).flags.df = s.flags.df := by
        rw [advance_df _ liveB, compare_df _ liveA, probe_df _ cursor.live]
      have kept : LoopKept s (advance (compare (probe s))) := by
        simp [LoopKept, regs, Regs.set]
      let best := if (slots index).marker.toNat < (slots oldest).marker.toNat then index else oldest
      have bestBound : best < 256 := by dsimp [best]; split <;> omega
      have markerOld := mapped oldest oldBound
      rw [← old] at markerOld
      have bestReg : (advance (compare (probe s))).regs.rcx = slotAddress table best := by
        rw [regs]
        simp [Regs.set, marker, markerOld, current, old, best]
        split <;> rfl
      have nextReg : (advance (compare (probe s))).regs.r14 = slotAddress table (index + 1) := by
        rw [regs]
        simp [Regs.set, current, slot_next]
      have nextCount : (advance (compare (probe s))).regs.rdx = BitVec.ofNat 64 n := by
        rw [regs]
        simp [Regs.set, count, count_decrement]
      have branchPc : (advance (compare (probe s))).rip =
          if n == 0 then sitePC base (28 : Site) else sitePC base (20 : Site) := by
        simpa [count, count_last n nBound] using pc
      cases n with
      | zero =>
        have at28 : Cursor base (28 : Site) (advance (compare (probe s))) :=
          ⟨by simpa using branchPc, live, by simpa [memory] using cursor.loaded⟩
        have move := move_at (j := 29) at28 (by rw [at28.here]; exact code.away 28)
          .r14 .rcx 3 (by decide +kernel) (by decide +kernel)
        let final := {(advance (compare (probe s))) with
          regs := (advance (compare (probe s))).regs.set .r14 ((advance (compare (probe s))).regs.get .rcx)
          rip := sitePC base (29 : Site)}
        change Replay base stop _ _ final ∧ Cursor base 29 final at move
        refine ⟨final, _, run.append move.1, move.2.here, ?_, ?_, move.2.live, ?_, ?_, ?_, ?_⟩
        · simp [Discv5.SessionPut.chooseFreeOrOldest, free, final, Regs.set, Regs.get, bestReg, best]
        · simpa [final] using memory
        · simpa [LoopKept, final, Regs.set] using kept
        · simpa [final] using direction
        · intro e member
          simp only [List.mem_append, List.mem_singleton] at member
          rcases member with before | rfl
          · exact noWrites e before
          · rfl
        · intro e member
          simp only [List.mem_append, List.mem_singleton] at member
          rcases member with before | rfl
          · exact bounded e before
          · simp [ReadBound]
      | succ n =>
        have at20 : Cursor base (20 : Site) (advance (compare (probe s))) :=
          ⟨by simpa using branchPc, live, by simpa [memory] using cursor.loaded⟩
        have mappedNext : ∀ j < 256, (slots j).marker =
            (advance (compare (probe s))).mem.readSize .q (slotAddress table j + 64#64) := by
          simpa [memory] using mapped
        obtain ⟨final, later, laterRun, finalPC, result, finalMem, finalLive, finalKept, finalDirection, laterWrites, laterReads⟩ :=
          ih (index + 1) best (advance (compare (probe s))) (by omega) (by omega) bestBound at20
            nextReg bestReg nextCount mappedNext
        refine ⟨final, events ++ later, run.append laterRun, finalPC, ?_, finalMem.trans memory, finalLive, kept.trans finalKept, finalDirection.trans direction, ?_, ?_⟩
        · simpa [Discv5.SessionPut.chooseFreeOrOldest, free, best] using result
        · intro e member
          rcases List.mem_append.mp member with before | after
          · exact noWrites e before
          · exact laterWrites e after
        · intro e member
          rcases List.mem_append.mp member with before | after
          · exact bounded e before
          · exact laterReads e after

end Discv5.SessionPut.X86_64
