import Proofs.Discv5SessionPutX86_64ScanReads
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem lookup_branch_wr {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (13 : Site) s) :
    ∃ events, Replay base stop s events (afterLookupTest s) ∧
      (afterLookupTest s).rip = (if s.regs.rax == 0#64 then sitePC base (16 : Site)
        else sitePC base (29 : Site)) ∧
      (afterLookupTest s).regs = s.regs.set .r14 s.regs.rax ∧
      (afterLookupTest s).mem = s.mem ∧ (afterLookupTest s).ms = none ∧
      (afterLookupTest s).flags.df = s.flags.df ∧
      (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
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
  refine ⟨[⟨s.rip, 3, none, none⟩] ++ [observe a i] ++ [observe b j], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [final]; exact (first.1.append runA).append runB
  · rw [final, branchEffect]
    have target' : sitePC base (16 : Site) + 48#64 = sitePC base (29 : Site) := by
      rw [← next]; exact target
    simp [Cc.eval, bz, next, target']
  · rw [final, branchEffect]
    simp [testEffect, a]
  · rw [final, branchEffect]
    simp [testEffect, a]
  · rw [final, branchEffect]
    simp [testEffect, a, cursor.live]
  · rw [final, branchEffect]
    simp [testEffect, a, Flags.logic, Flags.fromResult]

  · simp [observe, i, j]

  · simp [ReadBound, observe, i, j]

theorem scan_setup_wr {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (readable : ∀ j < 8, ReadRegion orig (s.regs.r15 + 8#64 + BitVec.ofNat 64 j))
    (code : LoopCode base stop) (cursor : Cursor base (16 : Site) s) :
    ∃ events, Replay base stop s events (scanSetup4 s) ∧
      Cursor base (20 : Site) (scanSetup4 s) ∧
      (scanSetup4 s).regs.r14 = s.mem.readSize .q (s.regs.r15 + 8#64) + 0x30db0#64 ∧
      (scanSetup4 s).regs.rcx = (scanSetup4 s).regs.r14 ∧
      (scanSetup4 s).regs.rdx = 256#64 ∧ (scanSetup4 s).mem = s.mem ∧
      LoopKept s (scanSetup4 s) ∧ (scanSetup4 s).flags.df = s.flags.df ∧
      (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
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
  refine ⟨_, ((r1.append r2).append r3).append r4, c4, ?_⟩
  simp only [e4, e3, e2, e1, Regs.set, LoopKept, Flags.add, Flags.fromResult, observe, true_and]
  constructor
  · simp
  · intro e member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with ((rfl | rfl) | rfl) | rfl
    · intro q n read j hj
      simp [observe, relative, Ea.addr, Ea.offset, Regs.get] at read
      obtain ⟨rfl, rfl⟩ := read
      exact readable j hj
    · simp [ReadBound, observe]
    · simp [ReadBound, observe]
    · simp [ReadBound, observe]



theorem select_miss_wr {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (contextRead : ∀ j < 8, ReadRegion orig (s.regs.r15 + 8#64 + BitVec.ofNat 64 j))
    (markerRead : ∀ k < 256, ∀ j < 8, ReadRegion orig (slotAddress (s.mem.readSize .q (s.regs.r15 + 8#64) + 0x30db0#64) k + 64#64 + BitVec.ofNat 64 j))
    (code : LoopCode base stop) (cursor : Cursor base (13 : Site) s)
    (miss : s.regs.rax = 0#64)
    (slots : Nat → Discv5.SessionFind.Slot)
    (mapped : ∀ j < 256, (slots j).marker = s.mem.readSize .q
      (slotAddress (s.mem.readSize .q (s.regs.r15 + 8#64) + 0x30db0#64) j + 64#64)) :
    ∃ t events, Replay base stop s events t ∧ t.rip = sitePC base (29 : Site) ∧
      t.regs.r14 = slotAddress (s.mem.readSize .q (s.regs.r15 + 8#64) + 0x30db0#64)
        (Discv5.SessionPut.chooseFreeOrOldest slots 256 0 0) ∧
      t.mem = s.mem ∧ t.ms = none ∧ LoopKept s t ∧ t.flags.df = s.flags.df ∧ (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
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
  obtain ⟨t, c, runC, pcC, selected, memC, liveC, keepC, dfC, writeC, readC⟩ :=
    scan_loop_wr code (by simpa [table] using markerRead) slots 256 0 0 (scanSetup4 mid) (by omega) (by omega) (by omega)
      at20 baseReg oldReg (by simpa using regdx) mapped'
  have keepA : LoopKept s mid := by simp [LoopKept, mid, regsA, Regs.set]
  refine ⟨t, (a ++ b) ++ c, (runA.append runB).append runC, pcC, selected,
    memC.trans (memB.trans memA), liveC, (keepA.trans keepB).trans keepC, dfC.trans (dfB.trans dfA), ?_, ?_⟩
  · intro e member
    simp only [List.mem_append] at member
    rcases member with (before | middle) | after
    · exact writeA e before
    · exact writeB e middle
    · exact writeC e after
  · intro e member
    simp only [List.mem_append] at member
    rcases member with (before | middle) | after
    · exact readA e before
    · exact readB e middle
    · exact readC e after


theorem select_hit_wr {base stop : Address} {s : Cpu}
    {orig : Cpu}
    (code : LoopCode base stop) (cursor : Cursor base (13 : Site) s)
    (hit : s.regs.rax ≠ 0#64) :
    ∃ t events, Replay base stop s events t ∧ t.rip = sitePC base (29 : Site) ∧
      t.regs.r14 = s.regs.rax ∧ t.mem = s.mem ∧ t.ms = none ∧ LoopKept s t ∧ t.flags.df = s.flags.df ∧ (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  obtain ⟨events, run, pc, regs, mem, live, df, noWrites, bounded⟩ := lookup_branch_wr (orig := orig) code cursor
  refine ⟨afterLookupTest s, events, run, ?_, ?_, mem, live, ?_, df, noWrites, bounded⟩
  · simpa [hit] using pc
  · simp [regs, Regs.set]
  · simp [LoopKept, regs, Regs.set]

end Discv5.SessionPut.X86_64
