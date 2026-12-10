import Proofs.Discv5SessionPutX86_64PublicSetup
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def publicProbeTrace (base current : Address) : List Access :=
  [⟨sitePC base (20 : Site), 4, some (current + 64#64, 8), none⟩,
   ⟨sitePC base (21 : Site), 3, none, none⟩,
   ⟨sitePC base (22 : Site), 2, none, none⟩]

def publicCompareTrace (base oldest : Address) : List Access :=
  [⟨sitePC base (23 : Site), 4, some (oldest + 64#64, 8), none⟩,
   ⟨sitePC base (24 : Site), 4, none, none⟩]

def publicAdvanceTrace (base : Address) : List Access :=
  [⟨sitePC base (25 : Site), 4, none, none⟩,
   ⟨sitePC base (26 : Site), 3, none, none⟩,
   ⟨sitePC base (27 : Site), 2, none, none⟩]

theorem probe_public_replay {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (20 : Site) s) :
    Replay base stop s (publicProbeTrace base s.regs.r14) (probe s) := by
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
  let mid : Cpu := {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r14 + 64#64)), rip := s.rip + 4#64}
  have testPc := (scan_test_zero mid (by simpa [mid] using cursor.live)).2.2.2.1
  change (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ mid).rip = _ at testPc
  have path := run.1
  change Replay base stop s ([⟨s.rip, 4, some (s.regs.r14 + 64#64, 8), none⟩] ++
    [observe mid ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
      observe (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ mid) ⟨.jcc .e 20, 2⟩]) _ at path
  rw [probe, effect]
  simpa only [publicProbeTrace, List.singleton_append, observe, cursor.here,
    show mid.rip = sitePC base (21 : Site) by exact a,
    show (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ mid).rip = sitePC base (22 : Site) by simpa [mid] using testPc.trans b] using path


theorem compare_public_replay {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (23 : Site) s) :
    Replay base stop s (publicCompareTrace base s.regs.rcx) (compare s) := by
  have a : s.rip + 4#64 = sitePC base (24 : Site) := by rw [cursor.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have run := scan_compare_replay cursor.loaded cursor.live cursor.here
    (by rw [cursor.here]; exact code.away 23) (by rw [a]; exact code.away 24)
  have effect := scan_compare_effect s cursor.live
  have midPc : (step ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rcx 64)), 4⟩ s).rip = sitePC base (24 : Site) := by
    rw [effect]; exact a
  have path := run.1
  simp only [observe] at path
  rw [midPc] at path
  simpa [compare, publicCompareTrace, relative, Ea.addr, Ea.offset, Regs.get, cursor.here] using path

theorem advance_public_replay {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (25 : Site) s) :
    Replay base stop s (publicAdvanceTrace base) (advance s) := by
  have a : s.rip + 4#64 = sitePC base (26 : Site) := by rw [cursor.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have b : s.rip + 4#64 + 3#64 = sitePC base (27 : Site) := by rw [cursor.here]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have c : s.rip + 4#64 + 3#64 + 2#64 + (-26#64) = sitePC base (20 : Site) := by rw [cursor.here]; exact scan_repeat_target base
  have ca : canonical (s.rip + 4#64 + 3#64 + 2#64 + (-26#64)) = true := by rw [c]; exact code.executable 20
  have run := scan_advance cursor.loaded cursor.live cursor.here
    (by rw [cursor.here]; exact code.away 25) (by rw [a]; exact code.away 26)
    (by rw [b]; exact code.away 27) ca
  have addEffect := Discv5.Bucket.X86_64.immediate_add s .r14 112 4 cursor.live
  let mid := step ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩ s
  have midLive : mid.ms = none := by simpa [mid, addEffect, Cpu.setRip, Cpu.setReg, Cpu.setFlags] using cursor.live
  have decPc := (scan_decrement mid midLive).2.2.2.2.1
  change (step ⟨.un .dec .q (.reg .rdx), 3⟩ mid).rip = _ at decPc
  have midPc : mid.rip = sitePC base (26 : Site) := by simpa [mid, addEffect, Cpu.setRip, Cpu.setReg, Cpu.setFlags] using a
  have endPc : (step ⟨.un .dec .q (.reg .rdx), 3⟩ mid).rip = sitePC base (27 : Site) := by
    rw [decPc]; simpa [mid, addEffect, Cpu.setRip, Cpu.setReg, Cpu.setFlags] using b
  have path := run.1
  change Replay base stop s ([observe s ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩] ++
    [observe mid ⟨.un .dec .q (.reg .rdx), 3⟩,
      observe (step ⟨.un .dec .q (.reg .rdx), 3⟩ mid) ⟨.jcc .ne (-26), 2⟩]) (advance s) at path
  simp only [observe] at path
  rw [midPc, endPc] at path
  simpa [publicAdvanceTrace, cursor.here] using path

def selectionTrace (base table : Address) (slots : Nat → Discv5.SessionFind.Slot) : Nat → Nat → Nat → List Access
  | 0, _, _ => []
  | n + 1, index, oldest =>
    publicProbeTrace base (slotAddress table index) ++
      if (slots index).marker = 0#64 then [] else
        publicCompareTrace base (slotAddress table oldest) ++ publicAdvanceTrace base ++
          if n = 0 then [⟨sitePC base (28 : Site), 3, none, none⟩]
          else selectionTrace base table slots n (index + 1)
            (if (slots index).marker.toNat < (slots oldest).marker.toNat then index else oldest)

theorem scan_loop_public {base stop table : Address} (code : LoopCode base stop)
    {orig : Cpu} (markerRead : ∀ j < 256, ∀ k < 8, ReadRegion orig (slotAddress table j + 64#64 + BitVec.ofNat 64 k))
    (slots : Nat → Discv5.SessionFind.Slot) (remaining : Nat) :
    ∀ (index oldest : Nat) (s : Cpu),
      0 < remaining → index + remaining ≤ 256 → oldest < 256 →
      Cursor base (20 : Site) s →
      s.regs.r14 = slotAddress table index → s.regs.rcx = slotAddress table oldest →
      s.regs.rdx = BitVec.ofNat 64 remaining →
      (∀ j < 256, (slots j).marker = s.mem.readSize .q (slotAddress table j + 64#64)) →
      ∃ t, Replay base stop s (selectionTrace base table slots remaining index oldest) t ∧ t.rip = sitePC base (29 : Site) ∧
        t.regs.r14 = slotAddress table (Discv5.SessionPut.chooseFreeOrOldest slots remaining index oldest) ∧
        t.mem = s.mem ∧ t.ms = none ∧ LoopKept s t ∧ t.flags.df = s.flags.df := by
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
      have canonical := probe_public_replay code cursor
      refine ⟨probe s, ?_, finalCursor.here, ?_, memory, finalCursor.live, ?_, probe_df s cursor.live⟩
      · simpa [selectionTrace, free, current] using canonical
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
      obtain ⟨_, _, _, memB, liveB, pcB⟩ := compare_run code cursorA
      have cursorB : Cursor base (25 : Site) (compare (probe s)) :=
        ⟨pcB, liveB, by simpa [memB] using cursorA.loaded⟩
      have canonical := ((probe_public_replay code cursor).append (compare_public_replay code cursorA)).append (advance_public_replay code cursorB)
      have traceRegs : (probe s).regs.rcx = s.regs.rcx := by
        obtain ⟨_, _, regs, _, _, _⟩ := probe_run code cursor
        simp [regs, Regs.set]
      have path : Replay base stop s
          ((publicProbeTrace base (slotAddress table index) ++ publicCompareTrace base (slotAddress table oldest)) ++ publicAdvanceTrace base)
          (advance (compare (probe s))) := by
        simpa [current, old, traceRegs] using canonical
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
        refine ⟨final, ?_, move.2.here, ?_, ?_, move.2.live, ?_, ?_⟩
        · simpa [selectionTrace, free, List.append_assoc, at28.here] using path.append move.1
        · simp [Discv5.SessionPut.chooseFreeOrOldest, free, final, Regs.set, Regs.get, bestReg, best]
        · simpa [final] using memory
        · simpa [LoopKept, final, Regs.set] using kept
        · simpa [final] using direction
      | succ n =>
        have at20 : Cursor base (20 : Site) (advance (compare (probe s))) :=
          ⟨by simpa using branchPc, live, by simpa [memory] using cursor.loaded⟩
        have mappedNext : ∀ j < 256, (slots j).marker =
            (advance (compare (probe s))).mem.readSize .q (slotAddress table j + 64#64) := by
          simpa [memory] using mapped
        obtain ⟨final, laterRun, finalPC, result, finalMem, finalLive, finalKept, finalDirection⟩ :=
          ih (index + 1) best (advance (compare (probe s))) (by omega) (by omega) bestBound at20
            nextReg bestReg nextCount mappedNext
        refine ⟨final, ?_, finalPC, ?_, finalMem.trans memory, finalLive, kept.trans finalKept, finalDirection.trans direction⟩
        · simpa [selectionTrace, free, best, List.append_assoc] using path.append laterRun
        · simpa [Discv5.SessionPut.chooseFreeOrOldest, free, best] using result

theorem selection_trace_congr (base table : Address) (a b : Nat → Discv5.SessionFind.Slot)
    (same : ∀ j < 256, (a j).marker = (b j).marker) (remaining : Nat) :
    ∀ index oldest, index + remaining ≤ 256 → oldest < 256 →
      selectionTrace base table a remaining index oldest = selectionTrace base table b remaining index oldest := by
  induction remaining with
  | zero => simp [selectionTrace]
  | succ n ih =>
    intro index oldest within oldestBound
    have m := same index (by omega)
    have old := same oldest oldestBound
    rw [selectionTrace, selectionTrace, m]
    split
    · rfl
    · cases n with
      | zero => rfl
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        apply congrArg
        have bestBound : (if (b index).marker.toNat < (b oldest).marker.toNat then index else oldest) < 256 := by split <;> omega
        simpa [m, old] using ih (index + 1)
          (if (b index).marker.toNat < (b oldest).marker.toNat then index else oldest) (by omega) bestBound

def lookupPublicTrace (base : Address) : List Access :=
  [⟨sitePC base (13 : Site), 3, none, none⟩,
   ⟨sitePC base (14 : Site), 3, none, none⟩,
   ⟨sitePC base (15 : Site), 2, none, none⟩]

def scanSetupPublicTrace (base context : Address) : List Access :=
  [⟨sitePC base (16 : Site), 4, some (context + 8#64, 8), none⟩,
   ⟨sitePC base (17 : Site), 7, none, none⟩,
   ⟨sitePC base (18 : Site), 3, none, none⟩,
   ⟨sitePC base (19 : Site), 5, none, none⟩]

theorem lookup_branch_public_replay {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (13 : Site) s) :
    Replay base stop s (lookupPublicTrace base) (afterLookupTest s) := by
  let a : Cpu := {s with regs := s.regs.set .r14 s.regs.rax, rip := sitePC base (14 : Site)}
  have first := move_at (j := 14) cursor (by rw [cursor.here]; exact code.away 13)
    .r14 .rax 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s _ a ∧ Cursor base 14 a at first
  have ae : a = {s with regs := s.regs.set .r14 s.regs.rax, rip := s.rip + 3#64} := by
    simp only [a, cursor.here, sitePC, offsets, BitVec.add_assoc]
    rfl
  let i : Instr := ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩
  let b : Cpu := step i a
  have testEffect : b = {a with flags := Flags.logic .q a.regs.r14 (a.oracle.bits a.oracle.cursor) a.flags, oracle := {a.oracle with cursor := a.oracle.cursor + 1}, rip := a.rip + 3#64} := by
    dsimp [b, i]
    rw [step_test_reg_reg .q .r14 .r14 first.2.live]
    simp [Cpu.getReg, Regs.get, Value.trunc_q, BitVec.and_self]
  have bpc : b.rip = sitePC base (15 : Site) := by
    simp only [testEffect, a, sitePC, offsets, BitVec.add_assoc]
    rfl
  have bm : b.mem = s.mem := by simp [testEffect, a]
  have bl : b.ms = none := by simp [testEffect, a, cursor.live]
  have bz : b.flags.zf = (s.regs.rax == 0#64) := by
    simp [testEffect, a, Regs.set, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]
  have target : b.rip + 2#64 + 48#64 = sitePC base (29 : Site) := by
    rw [bpc]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have next : b.rip + 2#64 = sitePC base (16 : Site) := by
    rw [bpc]; simp only [sitePC, offsets, BitVec.add_assoc]; rfl
  have can : canonical (b.rip + 2#64 + 48#64) = true := by rw [target]; exact code.executable 29
  let j : Instr := ⟨.jcc .ne 48, 2⟩
  have branchEffect := step_jcc .ne 48 bl (len := 2) (by intro _; exact can)
  have runA : Replay base stop a [observe a i] b := by
    have op : instructionAt (14 : Site) = i := by decide +kernel
    have fetch := fetch_site base a 14 first.2.loaded first.2.here
    rw [op] at fetch
    exact .next first.2.live (by rw [first.2.here]; exact code.away 14) fetch (.done _)
  have runB : Replay base stop b [observe b j] (step j b) := by
    have op : instructionAt (15 : Site) = j := by decide +kernel
    have fetch := fetch_site base b 15 (by simpa [bm] using cursor.loaded) bpc
    rw [op] at fetch
    exact .next bl (by rw [bpc]; exact code.away 15) fetch (.done _)
  have final : afterLookupTest s = step j b := by simp [afterLookupTest, b, i, j, ae]
  rw [final]
  simpa [lookupPublicTrace, observe, i, j, cursor.here, first.2.here, bpc] using
    (first.1.append runA).append runB

theorem scan_setup_public_replay {base stop : Address} {s : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (16 : Site) s) :
    Replay base stop s (scanSetupPublicTrace base s.regs.r15) (scanSetup4 s) := by
  have e1 : scanSetup1 s = {s with regs := (s.regs.set .r14 (s.mem.readSize .q (s.regs.r15 + 8#64))), rip := sitePC base (17 : Site)} := by
    unfold scanSetup1
    rw [step_mov_reg_mem .q .r14 _ cursor.live rfl, cursor.here]
    simp [relative, Ea.addr, Ea.offset, Value.writeView_q, Regs.get, sitePC, offsets, BitVec.add_assoc]
    rfl
  have c1 : Cursor base (17 : Site) (scanSetup1 s) := by
    exact ⟨by simp [e1], by simpa [e1] using cursor.live, by simpa [e1] using cursor.loaded⟩
  have e2 : scanSetup2 s = {(scanSetup1 s) with
      regs := ((scanSetup1 s).regs.set .r14 ((scanSetup1 s).regs.r14 + 0x30db0#64)),
      flags := (Flags.add .q (scanSetup1 s).regs.r14 0x30db0#64 (scanSetup1 s).flags),
      rip := sitePC base (18 : Site)} := by
    unfold scanSetup2
    simp [step, c1.live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.writeOperand, Regs.get, Regs.set, Value.trunc_q,
      Value.writeView_q, Flags.addResult, c1.here, sitePC, offsets, BitVec.add_assoc]
    rfl
  have c2 : Cursor base (18 : Site) (scanSetup2 s) := by
    exact ⟨by simp [e2], by simpa [e2] using c1.live, by simpa [e2] using c1.loaded⟩
  have e3 : scanSetup3 s = {(scanSetup2 s) with regs := ((scanSetup2 s).regs.set .rcx (scanSetup2 s).regs.r14), rip := sitePC base (19 : Site)} := by
    unfold scanSetup3
    rw [step_mov_reg_reg .q .rcx .r14 c2.live, c2.here]
    simp [Cpu.getReg, Regs.get, Value.writeView_q, sitePC, offsets, BitVec.add_assoc]
    rfl
  have c3 : Cursor base (19 : Site) (scanSetup3 s) := by
    exact ⟨by simp [e3], by simpa [e3] using c2.live, by simpa [e3] using c2.loaded⟩
  have e4 : scanSetup4 s = {(scanSetup3 s) with regs := ((scanSetup3 s).regs.set .rdx 256#64), rip := sitePC base (20 : Site)} := by
    unfold scanSetup4
    rw [step_mov_reg_imm .d .rdx 256 c3.live, c3.here]
    simp [Cpu.setReg, Regs.set, Value.writeView, Value.trunc, sitePC, offsets, BitVec.add_assoc]
    constructor <;> decide +kernel
  have c4 : Cursor base (20 : Site) (scanSetup4 s) := by
    exact ⟨by simp [e4], by simpa [e4] using c3.live, by simpa [e4] using c3.loaded⟩
  have r1 : Replay base stop s [observe s ⟨.mov .q (.reg .r14) (.mem (relative .r15 8)), 4⟩] (scanSetup1 s) := by
    have f := fetch_site base s 16 cursor.loaded cursor.here
    have op : instructionAt (16 : Site) = ⟨.mov .q (.reg .r14) (.mem (relative .r15 8)), 4⟩ := by decide +kernel
    rw [op] at f
    exact .next cursor.live (by rw [cursor.here]; exact code.away 16) f (.done _)
  have r2 : Replay base stop (scanSetup1 s) [observe (scanSetup1 s) ⟨.bin .add .q (.reg .r14) (.imm 0x30db0), 7⟩] (scanSetup2 s) := by
    have f := fetch_site base (scanSetup1 s) 17 c1.loaded c1.here
    have op : instructionAt (17 : Site) = ⟨.bin .add .q (.reg .r14) (.imm 0x30db0), 7⟩ := by decide +kernel
    rw [op] at f
    exact .next c1.live (by rw [c1.here]; exact code.away 17) f (.done _)
  have r3 : Replay base stop (scanSetup2 s) [observe (scanSetup2 s) ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩] (scanSetup3 s) := by
    have f := fetch_site base (scanSetup2 s) 18 c2.loaded c2.here
    have op : instructionAt (18 : Site) = ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩ := by decide +kernel
    rw [op] at f
    exact .next c2.live (by rw [c2.here]; exact code.away 18) f (.done _)
  have r4 : Replay base stop (scanSetup3 s) [observe (scanSetup3 s) ⟨.mov .d (.reg .rdx) (.imm 256), 5⟩] (scanSetup4 s) := by
    have f := fetch_site base (scanSetup3 s) 19 c3.loaded c3.here
    have op : instructionAt (19 : Site) = ⟨.mov .d (.reg .rdx) (.imm 256), 5⟩ := by decide +kernel
    rw [op] at f
    exact .next c3.live (by rw [c3.here]; exact code.away 19) f (.done _)
  simpa [scanSetupPublicTrace, observe, relative, Ea.addr, Ea.offset, Regs.get,
    cursor.here, c1.here, c2.here, c3.here] using ((r1.append r2).append r3).append r4

theorem select_miss_public {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (contextRead : ∀ j < 8, ReadRegion orig (s.regs.r15 + 8#64 + BitVec.ofNat 64 j))
    (markerRead : ∀ k < 256, ∀ j < 8, ReadRegion orig (slotAddress (s.mem.readSize .q (s.regs.r15 + 8#64) + 0x30db0#64) k + 64#64 + BitVec.ofNat 64 j))
    (code : LoopCode base stop) (cursor : Cursor base (13 : Site) s)
    (miss : s.regs.rax = 0#64)
    (slots : Nat → Discv5.SessionFind.Slot)
    (mapped : ∀ j < 256, (slots j).marker = s.mem.readSize .q
      (slotAddress (s.mem.readSize .q (s.regs.r15 + 8#64) + 0x30db0#64) j + 64#64)) :
    ∃ t, Replay base stop s ((lookupPublicTrace base ++ scanSetupPublicTrace base s.regs.r15) ++ selectionTrace base (s.mem.readSize .q (s.regs.r15 + 8#64) + 0x30db0#64) slots 256 0 0) t ∧ t.rip = sitePC base (29 : Site) ∧
      t.regs.r14 = slotAddress (s.mem.readSize .q (s.regs.r15 + 8#64) + 0x30db0#64)
        (Discv5.SessionPut.chooseFreeOrOldest slots 256 0 0) ∧
      t.mem = s.mem ∧ t.ms = none ∧ LoopKept s t ∧ t.flags.df = s.flags.df := by
  obtain ⟨a, runA, pcA, regsA, memA, liveA, dfA, writeA, readA⟩ := lookup_branch_wr (orig := orig) code cursor
  let mid := afterLookupTest s
  have at16 : Cursor base (16 : Site) mid := by
    exact ⟨by simpa [mid, miss] using pcA, liveA, by simpa [mid, memA] using cursor.loaded⟩
  obtain ⟨b, runB, at20, reg14, regcx, regdx, memB, keepB, dfB, writeB, readB⟩ := scan_setup_wr (by simpa [mid, regsA, Regs.set] using contextRead) code at16
  let table := s.mem.readSize .q (s.regs.r15 + 8#64) + 0x30db0#64
  have baseReg : (scanSetup4 mid).regs.r14 = slotAddress table 0 := by
    rw [reg14]
    simp [mid, regsA, memA, Regs.set, table, slotAddress, Discv5.SessionFind.X86_64.slotAddress]
  have oldReg : (scanSetup4 mid).regs.rcx = slotAddress table 0 := regcx.trans baseReg
  have mapped' : ∀ j < 256, (slots j).marker = (scanSetup4 mid).mem.readSize .q (slotAddress table j + 64#64) := by
    simpa [memB, mid, memA, table] using mapped
  obtain ⟨t, runC, pcC, selected, memC, liveC, keepC, dfC⟩ :=
    scan_loop_public code (by simpa [table] using markerRead) slots 256 0 0 (scanSetup4 mid) (by omega) (by omega) (by omega)
      at20 baseReg oldReg (by simpa using regdx) mapped'
  have keepA : LoopKept s mid := by simp [LoopKept, mid, regsA, Regs.set]
  have publicA := lookup_branch_public_replay code cursor
  have publicB := scan_setup_public_replay code at16
  refine ⟨t, ?_, pcC, selected, memC.trans (memB.trans memA), liveC,
    (keepA.trans keepB).trans keepC, dfC.trans (dfB.trans dfA)⟩
  simpa [mid, regsA, Regs.set, table] using (publicA.append publicB).append runC

theorem entry_to_miss_public {stop : Address} {authority : Discv5.SessionFind.X86_64.Authority} {s : Cpu}
    (live : s.ms = none) (loaded : ImageLoaded s.rip s.mem) (lower : 128 ≤ s.regs.rsp.toNat)
    (pushApart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ Discv5.Bucket.X86_64.spillAddress s (k + 1) + BitVec.ofNat 64 j)
    (code : LoopCode s.rip stop)
    (targetCanonical : canonical (findTarget s.rip) = true)
    (entry : Discv5.SessionFind.X86_64.Entry authority (findInput s))
    (stopOutside : ¬Discv5.SessionFind.X86_64.CodeRegion (findInput s) stop)
    (codeApart : ∀ i < Image.x86_64.length, FindUntouched s (s.rip + BitVec.ofNat 64 i))
    (ctx : ∀ i < 8, FindUntouched s (Discv5.SessionFind.X86_64.context s + BitVec.ofNat 64 i))
    (id : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.needle s + BitVec.ofNat 64 i))
    (ep : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.endpoint s + BitVec.ofNat 64 i))
    (slots : ∀ j < 256, ∀ i < 72, FindUntouched s
      (Discv5.SessionFind.X86_64.slotAddress (Discv5.SessionFind.X86_64.table s) j + BitVec.ofNat 64 i))
    (miss : Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData s)
      (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s) = none) :
    ∃ u t child, Replay s.rip stop s
      ((findSetupTrace s ++ child) ++ ((lookupPublicTrace s.rip ++ scanSetupPublicTrace s.rip s.regs.rdi) ++
        selectionTrace s.rip (Discv5.SessionFind.X86_64.table s) (Discv5.SessionFind.X86_64.slotData s) 256 0 0)) t ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧
      Discv5.SessionFind.X86_64.ABI (findInput s) u ∧
      Cursor s.rip (29 : Site) t ∧
      t.regs.r14 = slotAddress (Discv5.SessionFind.X86_64.table s)
        (Discv5.SessionPut.chooseFreeOrOldest (Discv5.SessionFind.X86_64.slotData s) 256 0 0) ∧
      t.mem = u.mem ∧ LoopKept u t ∧ t.flags.df = s.flags.df := by
  have setup := reaches_find_public_replay live loaded lower pushApart code.away targetCanonical
  obtain ⟨u, child, childRun, completed, result, abi, grants, frame⟩ :=
    find_checked_call_at_stop entry (base := s.rip) rfl stopOutside
  have pc := completed.2.trans (find_input_resume s)
  have resultOrig := find_result_original s (fun i hi => (ctx i hi).1) id ep
    (fun j hj i hi => (slots j hj i hi).1)
  have zero : u.regs.rax = 0#64 := by
    rw [result, resultOrig]
    simp [Discv5.SessionFind.X86_64.resultAddress, miss]
  have at13 : Cursor s.rip (13 : Site) u :=
    ⟨pc, by simpa [entry.running] using abi.2.2.2.2.2.2.2.2.1,
      find_final_parent_image s u loaded frame codeApart⟩
  have r15 : u.regs.r15 = s.regs.rdi := by
    exact abi.2.2.2.2.2.2.2.1.trans (find_input_registers s).2.2.2.2.1
  have table : u.mem.readSize .q (u.regs.r15 + 8#64) + 0x30db0#64 =
      Discv5.SessionFind.X86_64.table s := by
    rw [r15]
    unfold Discv5.SessionFind.X86_64.table Discv5.SessionFind.X86_64.context
    have word := find_final_word s u (Discv5.SessionFind.X86_64.context s) frame ctx
    simpa [Discv5.SessionFind.X86_64.context, Discv5.SessionFind.sessionsOffset] using congrArg (fun x : Address => x + 0x30db0#64) word
  have mapped : ∀ j < 256, (Discv5.SessionFind.X86_64.slotData s j).marker =
      u.mem.readSize .q (slotAddress (u.mem.readSize .q (u.regs.r15 + 8#64) + 0x30db0#64) j + 64#64) := by
    intro j hj
    rw [table]
    change s.mem.readSize .q (slotAddress (Discv5.SessionFind.X86_64.table s) j + 64#64) = _
    symm
    apply find_final_word s u _ frame
    intro i hi
    have a := slots j hj (64 + i) (by omega)
    simpa [slotAddress, BitVec.ofNat_add, BitVec.add_assoc] using a
  have view := find_input_public_view s (fun i hi => (ctx i hi).1) id ep
    (fun j hj i hi => (slots j hj i hi).1)
  have contextRead : ∀ j < 8, ReadRegion s (u.regs.r15 + 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    apply Or.inl; apply Or.inl
    have h := Discv5.Bucket.X86_64.offset_in (Discv5.SessionFind.X86_64.context_valid entry) hj
    simpa [Discv5.SessionFind.X86_64.context, r15, view.1] using h
  have markerRead : ∀ k < 256, ∀ j < 8, ReadRegion s
      (slotAddress (u.mem.readSize .q (u.regs.r15 + 8#64) + 0x30db0#64) k + 64#64 + BitVec.ofNat 64 j) := by
    intro k hk j hj
    apply Or.inl; apply Or.inr; apply Or.inr; apply Or.inl
    have h := Discv5.SessionFind.X86_64.table_span entry (index := k) (off := 64) (width := 8) hk (by decide) j hj
    simpa [table, view.2.2.2.1, slotAddress] using h
  obtain ⟨t, laterRun, finalPC, chosen, finalMem, finalLive, kept, direction⟩ :=
    select_miss_public contextRead markerRead code at13 zero (Discv5.SessionFind.X86_64.slotData s) mapped
  have df : t.flags.df = s.flags.df := direction.trans (abi.2.2.2.2.2.2.2.2.2.1.trans (find_input_registers s).2.2.2.2.2.2.2.2.2)
  refine ⟨u, t, child, ?_, completed, frame, abi,
    ⟨finalPC, finalLive, by simpa [finalMem] using at13.loaded⟩, ?_, finalMem, kept, df⟩
  · rw [table, r15] at laterRun
    exact (setup.append childRun).append laterRun
  · simpa [table] using chosen

theorem entry_to_hit_public {stop : Address} {authority : Discv5.SessionFind.X86_64.Authority} {s : Cpu}
    (live : s.ms = none) (loaded : ImageLoaded s.rip s.mem) (lower : 128 ≤ s.regs.rsp.toNat)
    (pushApart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ Discv5.Bucket.X86_64.spillAddress s (k + 1) + BitVec.ofNat 64 j)
    (code : LoopCode s.rip stop)
    (targetCanonical : canonical (findTarget s.rip) = true)
    (entry : Discv5.SessionFind.X86_64.Entry authority (findInput s))
    (stopOutside : ¬Discv5.SessionFind.X86_64.CodeRegion (findInput s) stop)
    (codeApart : ∀ i < Image.x86_64.length, FindUntouched s (s.rip + BitVec.ofNat 64 i))
    (ctx : ∀ i < 8, SpillApart s (Discv5.SessionFind.X86_64.context s + BitVec.ofNat 64 i))
    (id : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.needle s + BitVec.ofNat 64 i))
    (ep : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.endpoint s + BitVec.ofNat 64 i))
    (slots : ∀ j < 256, ∀ i < 72, SpillApart s
      (Discv5.SessionFind.X86_64.slotAddress (Discv5.SessionFind.X86_64.table s) j + BitVec.ofNat 64 i))
    (index : Nat)
    (hit : Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData s)
      (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s) = some index)
    (nonzero : slotAddress (Discv5.SessionFind.X86_64.table s) index ≠ 0#64) :
    ∃ u t child, Replay s.rip stop s ((findSetupTrace s ++ child) ++ lookupPublicTrace s.rip) t ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧
      Discv5.SessionFind.X86_64.ABI (findInput s) u ∧
      Cursor s.rip (29 : Site) t ∧
      t.regs.r14 = slotAddress (Discv5.SessionFind.X86_64.table s) index ∧
      t.mem = u.mem ∧ LoopKept u t ∧ t.flags.df = s.flags.df := by
  have setup := reaches_find_public_replay live loaded lower pushApart code.away targetCanonical
  obtain ⟨u, child, childRun, completed, result, abi, grants, frame⟩ :=
    find_checked_call_at_stop entry (base := s.rip) rfl stopOutside
  have pc := completed.2.trans (find_input_resume s)
  have resultOrig := find_result_original s ctx id ep slots
  have value : u.regs.rax = slotAddress (Discv5.SessionFind.X86_64.table s) index := by
    rw [result, resultOrig]
    simp [Discv5.SessionFind.X86_64.resultAddress, hit, slotAddress]
  have at13 : Cursor s.rip (13 : Site) u :=
    ⟨pc, by simpa [entry.running] using abi.2.2.2.2.2.2.2.2.1,
      find_final_parent_image s u loaded frame codeApart⟩
  obtain ⟨later, laterRun, finalPC, regs, finalMem, finalLive, direction, noWrites, reads⟩ :=
    lookup_branch_wr (orig := s) code at13
  let t := afterLookupTest u
  have chosen : t.regs.r14 = u.regs.rax := by simp [t, regs, Regs.set]
  have kept : LoopKept u t := by simp [LoopKept, t, regs, Regs.set]
  have finalPC : t.rip = sitePC s.rip (29 : Site) := by simpa [t, value, nonzero] using finalPC
  have df : t.flags.df = s.flags.df := direction.trans (abi.2.2.2.2.2.2.2.2.2.1.trans (find_input_registers s).2.2.2.2.2.2.2.2.2)
  have publicRun := lookup_branch_public_replay code at13
  refine ⟨u, afterLookupTest u, child, (setup.append childRun).append publicRun, completed, frame, abi,
    ⟨finalPC, finalLive, by simpa [finalMem] using at13.loaded⟩, chosen.trans value, finalMem, kept, df⟩

def selectionParentTail (s : Cpu) : List Access :=
  if Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData s)
      (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s) = none then
    (lookupPublicTrace s.rip ++ scanSetupPublicTrace s.rip s.regs.rdi) ++
      selectionTrace s.rip (Discv5.SessionFind.X86_64.table s) (Discv5.SessionFind.X86_64.slotData s) 256 0 0
  else lookupPublicTrace s.rip

theorem entry_selection_public {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : StagePolicy authority g1 g2 stop s) (lower : 128 ≤ s.regs.rsp.toNat) :
    ∃ u v child, Replay s.rip stop s ((findSetupTrace s ++ child) ++ selectionParentTail s) v ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧
      Discv5.SessionFind.X86_64.ABI (findInput s) u ∧ Cursor s.rip (29 : Site) v ∧
      v.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      v.mem = u.mem ∧ LoopKept u v ∧ v.flags.df = s.flags.df := by
  cases hit : Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData s)
      (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s) with
  | none =>
    obtain ⟨u, v, child, run, done, frame, abi, cursor, chosen, mem, kept, df⟩ :=
      entry_to_miss_public p.live p.loaded lower p.pushApart p.code p.findCanonical p.findEntry p.findStop
        p.codeApart p.ctx p.id p.endpoint p.slots hit
    refine ⟨u, v, child, ?_, done, frame, abi, cursor, ?_, mem, kept, df⟩
    · simpa only [selectionParentTail, hit, if_true] using run
    · simpa [Discv5.SessionPut.ExpectedX86_64.selectedAddress, Discv5.SessionPut.selected,
        Discv5.SessionFind.slotCount, hit] using chosen
  | some index =>
    have nonzero : slotAddress (Discv5.SessionFind.X86_64.table s) index ≠ 0#64 := by
      simpa [Discv5.SessionPut.ExpectedX86_64.selectedAddress, Discv5.SessionPut.selected, hit] using
        (selected_address_bounds s p.tableNonzero p.tableValid).1
    obtain ⟨u, v, child, run, done, frame, abi, cursor, chosen, mem, kept, df⟩ :=
      entry_to_hit_public p.live p.loaded lower p.pushApart p.code p.findCanonical p.findEntry p.findStop
        p.codeApart (fun i hi => (p.ctx i hi).1) p.id p.endpoint
        (fun j hj i hi => (p.slots j hj i hi).1) index hit nonzero
    refine ⟨u, v, child, ?_, done, frame, abi, cursor, ?_, mem, kept, df⟩
    · simpa only [selectionParentTail, hit, Option.some_ne_none, if_false] using run
    · simpa [Discv5.SessionPut.ExpectedX86_64.selectedAddress, Discv5.SessionPut.selected, hit] using chosen

theorem selection_parent_tail_public {a b : Cpu}
    (pub : Discv5.SessionPut.ExpectedX86_64.PublicInputs a b) : selectionParentTail a = selectionParentTail b := by
  have found : Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData a)
      (Discv5.SessionFind.X86_64.request a) (Discv5.SessionFind.X86_64.endpointBytes a) =
      Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData b)
      (Discv5.SessionFind.X86_64.request b) (Discv5.SessionFind.X86_64.endpointBytes b) := by
    unfold Discv5.SessionFind.reference
    exact search_occupied_congr _ _ _ _ _ _
      (fun k hk => ⟨pub.markers k hk, pub.identifier k hk, pub.recordEndpoint k hk⟩)
      pub.request pub.endpointBytes 256 0 (by omega)
  unfold selectionParentTail
  rw [found]
  split
  · rw [pub.pc, pub.scratch, pub.table]
    rw [selection_trace_congr _ _ _ _ pub.markers 256 0 0 (by omega) (by omega)]
  · rw [pub.pc]

theorem paired_selection_public {aa ab : Discv5.SessionFind.X86_64.Authority}
    {a1 a2 b1 b2 : Discv5.Copy.X86_64.Grants} {sa sb : Address} {a b : Cpu}
    (pa : StagePolicy aa a1 a2 sa a) (pb : StagePolicy ab b1 b2 sb b)
    (lowA : 128 ≤ a.regs.rsp.toNat) (lowB : 128 ≤ b.regs.rsp.toNat)
    (pub : Discv5.SessionPut.ExpectedX86_64.PublicInputs a b) :
    ∃ ua ub va vb childA childB events,
      Replay a.rip sa a events va ∧ Replay b.rip sb b events vb ∧
      Discv5.SessionFind.X86_64.Completed (findInput a) ua childA ∧
      Discv5.SessionFind.X86_64.Completed (findInput b) ub childB ∧
      Discv5.SessionFind.X86_64.Frame (findInput a) ua.mem ∧
      Discv5.SessionFind.X86_64.Frame (findInput b) ub.mem ∧
      Discv5.SessionFind.X86_64.ABI (findInput a) ua ∧
      Discv5.SessionFind.X86_64.ABI (findInput b) ub ∧
      Cursor a.rip (29 : Site) va ∧ Cursor b.rip (29 : Site) vb ∧
      va.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress a ∧
      vb.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress b ∧
      va.mem = ua.mem ∧ vb.mem = ub.mem ∧ LoopKept ua va ∧ LoopKept ub vb ∧
      va.flags.df = a.flags.df ∧ vb.flags.df = b.flags.df := by
  obtain ⟨ua, va, ca, runA, doneA, frameA, abiA, cursorA, chosenA, memA, keptA, dfA⟩ := entry_selection_public pa lowA
  obtain ⟨ub, vb, cb, runB, doneB, frameB, abiB, cursorB, chosenB, memB, keptB, dfB⟩ := entry_selection_public pb lowB
  have sameChild := actual_find_trace_public pa pb pub doneA doneB
  have sameSetup := find_setup_trace_public pub
  have sameTail := selection_parent_tail_public pub
  refine ⟨ua, ub, va, vb, ca, cb, (findSetupTrace a ++ ca) ++ selectionParentTail a,
    runA, ?_, doneA, doneB, frameA, frameB, abiA, abiB, cursorA, cursorB, chosenA, chosenB,
    memA, memB, keptA, keptB, dfA, dfB⟩
  rw [sameChild, sameSetup, sameTail]
  exact runB

end Discv5.SessionPut.X86_64
