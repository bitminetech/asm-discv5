import Proofs.Discv5ChallengeFindARM64Step
import Proofs.Discv5ChallengeFindARM64Loans

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

def event (base : Address) (i : Site) : Access := ⟨sitePC base i, none, none⟩

structure LoopState (initial s : State) (site : Site) (index count : Nat) : Prop where
  cursor : Cursor initial site s
  needle : s.readReg64 (.gpr 19) = ARM64.needle initial
  endpoint : s.readReg64 (.gpr 20) = ARM64.endpoint initial
  fallback : s.readReg64 (.gpr 21) = any initial
  slot : s.readReg64 (.gpr 22) = slotAddress (table initial) index
  count : s.readReg64 (.gpr 23) = BitVec.ofNat 64 count
  clock : s.readReg64 (.gpr 25) = ARM64.clock initial + 1#64

def scratchTrace (s : State) : List Access :=
  setupTrace s ++ [event s.pc 7, event s.pc 8, event s.pc 9, event s.pc 10]

private theorem entry_cursor {s : State} (entry : Entry s) : Cursor s 7 (pushed s 6) := by
  have stackBase : (Discv5.Bucket.ARM64.stack s).base = (stack s).base := rfl
  have memory : (pushed s 6).mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base
      (Discv5.Bucket.ARM64.savedBytes s 6) := rfl
  have sp : (pushed s 6).sp = (Discv5.Bucket.ARM64.stack s).base := rfl
  have pc : (pushed s 6).pc = sitePC s.pc 7 := rfl
  rw [stackBase] at memory sp
  have running : (pushed s 6).status = .Running := by
    change s.status = .Running
    exact entry.running
  have stored : (pushed s 6).mem = spilled s := by
    unfold spilled
    exact memory
  refine ⟨pc, running, stored.symm ▸ MemoryFrame.initial s, sp, ?_⟩
  refine ⟨?_, ?_⟩
  · unfold pushed ambient
    rfl
  · intro r keep
    have avoid (h : r = 29#5) : False := by
      subst r
      contradiction
    by_cases zr : r = 31#5
    · subst r
      rfl
    · have neqZero : (r == 31#5) = false := beq_eq_false_iff_ne.mpr zr
      simp only [pushed, State.readReg64, State.setPC, State.setMem, State.writeReg64,
        RegFile.read, RegFile.write, neqZero, Bool.false_eq_true, if_false]
      simp
      intro bad
      exact (avoid bad).elim

private theorem prepared_stack {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (setupTrace s) t ∧ Cursor s 7 t ∧ t.mem = spilled s ∧
      ∀ r : BitVec 5, r.toNat < 4 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have mem : (pushed s 6).mem = spilled s := by
    change s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6) = _
    rfl
  refine ⟨pushed s 6, ?_, ?_, mem, ?_⟩
  · exact setup entry
  · exact entry_cursor entry
  · intro r low
    let saved := (s.setMem (spilled s)).writeReg64 .sp (stack s).base
    have neq : r ≠ 29#5 := by intro eq; rw [eq] at low; contradiction
    have kept := write_other saved 29 r (stack s).base (sitePC s.pc 7) neq
    exact kept

private theorem move_inputs {s u : State} (entry : Entry s) (c7 : Cursor s 7 u)
    (regs : ∀ r : BitVec 5, r.toNat < 4 → u.readReg64 (.gpr r) = s.readReg64 (.gpr r)) :
    ∃ t, Replay s.pc (returnPC s) u [event s.pc 7, event s.pc 8, event s.pc 9, event s.pc 10] t ∧
      Cursor s 11 t ∧ t.mem = u.mem ∧ t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 19) = needle s ∧ t.readReg64 (.gpr 20) = endpoint s ∧
      t.readReg64 (.gpr 21) = any s := by
  let t8 := writeAt u 28 (u.readReg64 .x0) (sitePC s.pc 8)
  let t9 := writeAt t8 19 (t8.readReg64 .x1) (sitePC s.pc 9)
  let t10 := writeAt t9 20 (t9.readReg64 .x2) (sitePC s.pc 10)
  let t11 := writeAt t10 21 (t10.readReg64 (.gpr 3)) (sitePC s.pc 11)
  obtain ⟨move8, c8⟩ := c7.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  obtain ⟨move9, c9⟩ := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  obtain ⟨move10, c10⟩ := c9.moveAt (j := 10) entry 20 2 (by decide) (by decide) rfl rfl
  obtain ⟨move11, c11⟩ := c10.moveAt (j := 11) entry 21 3 (by decide) (by decide) rfl rfl
  refine ⟨t11, move8.append (move9.append (move10.append move11)), c11, rfl, ?_, ?_, ?_, ?_⟩
  · exact (write_other t10 21 28 _ _ (by decide)).trans ((write_other t9 20 28 _ _ (by decide)).trans
      ((write_other t8 19 28 _ _ (by decide)).trans
      ((write_same u 28 _ _ (by decide)).trans (regs 0 (by decide)))))
  · exact (write_other t10 21 19 _ _ (by decide)).trans ((write_other t9 20 19 _ _ (by decide)).trans
      ((write_same t8 19 _ _ (by decide)).trans ((write_other u 28 1 _ _ (by decide)).trans (regs 1 (by decide)))))
  · exact (write_other t10 21 20 _ _ (by decide)).trans
      ((write_same t9 20 _ _ (by decide)).trans ((write_other t8 19 2 _ _ (by decide)).trans
      ((write_other u 28 2 _ _ (by decide)).trans (regs 2 (by decide)))))
  · exact (write_same t10 21 _ _ (by decide)).trans ((write_other t9 20 3 _ _ (by decide)).trans
      ((write_other t8 19 3 _ _ (by decide)).trans ((write_other u 28 3 _ _ (by decide)).trans (regs 3 (by decide)))))

theorem prepare_scratch {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (scratchTrace s) t ∧ Cursor s 11 t ∧
      t.mem = spilled s ∧ t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 19) = needle s ∧ t.readReg64 (.gpr 20) = endpoint s ∧
      t.readReg64 (.gpr 21) = any s := by
  obtain ⟨u, first, c7, stack, regs⟩ := prepared_stack entry
  obtain ⟨t, next, c11, mem, scratch, needle, ep, fallback⟩ := move_inputs entry c7 regs
  exact ⟨t, first.append next, c11, mem.trans stack, scratch, needle, ep, fallback⟩


def contextTrace (s : State) : List Access :=
  [⟨sitePC s.pc 11, some (clockAddress s, 8), none⟩, event s.pc 12,
    ⟨sitePC s.pc 13, some (context s, 8), none⟩]

theorem prepare_context {s u : State} (entry : Entry s) (c : Cursor s 11 u)
    (mem : u.mem = spilled s) (scr : u.readReg64 (.gpr 28) = s.readReg64 .x0) :
    ∃ t, Replay s.pc (returnPC s) u (contextTrace s) t ∧ Cursor s 14 t ∧
      t.readReg64 (.gpr 9) = s.mem.read64 (context s) ∧
      t.readReg64 (.gpr 25) = clock s + 1#64 ∧
      t.mem = u.mem ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 25#5 → t.readReg64 (.gpr r) = u.readReg64 (.gpr r) := by
  have clkAddr : u.readReg64 (.gpr 28) + 24#64 = clockAddress s := by rw [scr]; rfl
  have clkRead : u.mem.canRead (clockAddress s) 8 = true := mem.symm ▸ (clock_spill entry).1
  let a := writeAt u 25 (u.mem.read64 (clockAddress s)) (sitePC s.pc 12)
  obtain ⟨readClock, c12⟩ := c.loadWordAt (j := 12) entry 25 28 24 (clockAddress s)
    (by decide) (by decide) clkAddr clkRead rfl rfl
  let b := writeAt a 25 (a.readReg64 (.gpr 25) + 1#64) (sitePC s.pc 13)
  obtain ⟨adjust, c13⟩ := c12.addAt (j := 13) entry 25 25 1 (by decide) (by decide) rfl rfl
  have ctxAddr : b.readReg64 (.gpr 28) + 8#64 = context s := by
    unfold b a
    rw [write_other _ _ _ _ _ (by decide), write_other _ _ _ _ _ (by decide), scr]
    rfl
  have ctxRead : b.mem.canRead (context s) 8 = true := mem.symm ▸ (context_spill entry).1
  obtain ⟨readContext, c14⟩ := c13.loadWordAt (j := 14) entry 9 28 8 (context s)
    (by decide) (by decide) ctxAddr ctxRead rfl rfl
  refine ⟨_, readClock.append (adjust.append readContext), c14, ?_, ?_, rfl, ?_⟩
  · rw [write_same _ _ _ _ (by decide)]
    exact (congrArg (·.read64 (context s)) mem).trans (context_spill entry).2
  · rw [write_other _ _ _ _ _ (by decide)]
    change b.readReg64 (.gpr 25) = _
    unfold b a
    rw [write_same _ _ _ _ (by decide), write_same _ _ _ _ (by decide), mem]
    exact congrArg (· + 1#64) (clock_spill entry).2
  · intro r not9 not25
    exact (write_other b 9 r _ _ not9).trans ((write_other a 25 r _ _ not25).trans (write_other u 25 r _ _ not25))

private theorem keepPiece (entry : Entry initial) (i j : Site) (cursor : Cursor initial i s)
    (before after : Address) (part : BitVec 16) (shift : Nat)
    (code : instructions[i.val]! = .moveWide .W64 .MOVK (.gpr 10) part shift)
    (atReg : s.readReg64 (.gpr 10) = before)
    (value : (before &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift) = after)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s 10 after (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  apply cursor.write entry 10 _ (by decide)
  · rw [code]
    change writeAt s 10
        ((s.readReg64 (.gpr 10) &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift))
        (s.pc + 4#64) = _
    rw [atReg, value, cursor.pc, site_add _ i j _ next]
  · rw [code]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc

def offsetTrace (base : Address) : List Access :=
  [event base 14, event base 15, event base 16, event base 17]

theorem prepare_offset {s start : State} (entry : Entry s) (c14 : Cursor s 14 start) :
    ∃ t, Replay s.pc (returnPC s) start (offsetTrace s.pc) t ∧ Cursor s 18 t ∧
      t.readReg64 (.gpr 10) = BitVec.ofNat 64 challengesOffset ∧
      t.mem = start.mem ∧
      ∀ r : BitVec 5, r ≠ 10#5 → t.readReg64 (.gpr r) = start.readReg64 (.gpr r) := by
  let t14 := start
  let t15 := writeAt t14 10 0x7db0 (sitePC s.pc 15)
  let t16 := writeAt t15 10 0x37db0 (sitePC s.pc 16)
  let t17 := writeAt t16 10 0x37db0 (sitePC s.pc 17)
  let t18 := writeAt t17 10 0x37db0 (sitePC s.pc 18)
  have movz := c14.constantAt (j := 15) entry 10 0x7db0 (by decide) (by decide) rfl rfl
  have c15 : Cursor s 15 t15 := movz.2
  have movk1 := keepPiece entry 15 16 c15 0x7db0 0x37db0 3 16 rfl rfl rfl rfl
  have c16 : Cursor s 16 t16 := movk1.2
  have movk2 := keepPiece entry 16 17 c16 0x37db0 0x37db0 0 32 rfl rfl rfl rfl
  have c17 : Cursor s 17 t17 := movk2.2
  have movk3 := keepPiece entry 17 18 c17 0x37db0 0x37db0 0 48 rfl rfl rfl rfl
  have c18 : Cursor s 18 t18 := movk3.2
  refine ⟨t18, movz.1.append (movk1.1.append (movk2.1.append movk3.1)), c18, ?_, rfl, ?_⟩
  · exact write_same _ _ _ _ (by decide)
  · intro r outside
    exact (write_other t17 10 r 0x37db0 (sitePC s.pc 18) outside).trans
      ((write_other t16 10 r 0x37db0 (sitePC s.pc 17) outside).trans
      ((write_other t15 10 r 0x37db0 (sitePC s.pc 16) outside).trans
        (write_other t14 10 r 0x7db0 (sitePC s.pc 15) outside)))

def setupLoopTrace (base : Address) : List Access :=
  [event base 18, event base 19, event base 20]

theorem prepare_loop {s start : State} (entry : Entry s) (c18 : Cursor s 18 start)
    (stateWord : start.readReg64 (.gpr 9) = s.mem.read64 (context s))
    (constant : start.readReg64 (.gpr 10) = BitVec.ofNat 64 challengesOffset) :
    ∃ t, Replay s.pc (returnPC s) start (setupLoopTrace s.pc) t ∧ Cursor s 21 t ∧
      t.readReg64 (.gpr 22) = slotAddress (table s) 0 ∧
      t.readReg64 (.gpr 23) = BitVec.ofNat 64 slotCount ∧ t.readReg64 (.gpr 24) = 0#64 ∧
      t.mem = start.mem ∧
      ∀ r : BitVec 5, r ≠ 22#5 → r ≠ 23#5 → r ≠ 24#5 → t.readReg64 (.gpr r) = start.readReg64 (.gpr r) := by
  let a := writeAt start 22 (table s) (sitePC s.pc 19)
  have addition : Replay s.pc (returnPC s) start [event s.pc 18] a ∧ Cursor s 19 a := by
    apply c18.write entry 22 _ (by decide)
    · change execInstWithSvc noSyscalls (.addSubShift .W64 .ADD (.gpr 22) (.gpr 9) (.gpr 10) .LSL 0) start = _
      have flags : (evalAddSub .W64 .ADD (start.readReg64 (.gpr 9)) (start.readReg64 (.gpr 10)) none).2 = none := rfl
      simp only [execInstWithSvc, execAddSubShift, shiftVal, shift64, show (0 : Nat) % 64 = 0 from rfl,
        BitVec.shiftLeft_zero, State.readReg]
      rw [Discv5.Model.Closer.ARM64.add_exact, flags, stateWord]
      have here : start.pc + 4#64 = sitePC s.pc 19 := c18.pc.symm ▸ site_add s.pc 18 19 4#64 rfl
      change writeAt start 22 (s.mem.read64 (context s) + start.readReg64 (.gpr 10)) (start.pc + 4#64) = _
      rw [here, constant]
      rfl
    · exact congrArg (fun ip => (⟨ip, none, none⟩ : Access)) c18.pc
  obtain ⟨spare, c20⟩ := addition.2.constantAt (j := 20) entry 24 0 (by decide) (by decide) rfl rfl
  obtain ⟨count, c21⟩ := c20.constantAt (j := 21) entry 23 32 (by decide) (by decide) rfl rfl
  refine ⟨_, addition.1.append (spare.append count), c21, ?_, ?_, ?_, rfl, ?_⟩
  · rw [write_other _ _ _ _ _ (by decide), write_other _ _ _ _ _ (by decide)]
    change a.readReg64 (.gpr 22) = _
    rw [write_same _ _ _ _ (by decide)]
    change table s = table s + 0#64
    rw [BitVec.add_zero]
  · exact write_same _ _ _ _ (by decide)
  · rw [write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide)]
    rfl
  · intro r nr22 nr23 nr24
    let b := writeAt a 24 0 (sitePC s.pc 20)
    exact (write_other b 23 r _ _ nr23).trans ((write_other a 24 r _ _ nr24).trans
      (write_other start 22 r _ _ nr22))

def prepareTrace (s : State) : List Access :=
  scratchTrace s ++ contextTrace s ++ offsetTrace s.pc ++ setupLoopTrace s.pc

theorem prepare {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ LoopState s t 21 0 slotCount ∧
      t.readReg64 (.gpr 24) = 0#64 ∧ t.mem = spilled s := by
  obtain ⟨a, prefixRun, ca, mem, scratch, needle, endpoint, fallback⟩ := prepare_scratch entry
  obtain ⟨b, ctx, cb, word, clock, memB, regs⟩ := prepare_context entry ca mem scratch
  obtain ⟨c, offset, cc, constant, memC, more⟩ := prepare_offset entry cb
  obtain ⟨t, first, ready, slot, count, spare, memT, keep⟩ :=
    prepare_loop entry cc ((more 9 (by decide)).trans word) constant
  have preserve (r : BitVec 5) (low : r = 19#5 ∨ r = 20#5 ∨ r = 21#5) :
      t.readReg64 (.gpr r) = a.readReg64 (.gpr r) := by
    rcases low with rfl | rfl | rfl
    all_goals
      exact (keep _ (by decide) (by decide) (by decide)).trans
        ((more _ (by decide)).trans (regs _ (by decide) (by decide)))
  refine ⟨t, ?_, ⟨ready, (preserve _ (.inl rfl)).trans needle, (preserve _ (.inr (.inl rfl))).trans endpoint,
    (preserve _ (.inr (.inr rfl))).trans fallback, slot, count,
    (keep 25 (by decide) (by decide) (by decide)).trans ((more 25 (by decide)).trans clock)⟩, spare, memT.trans (memC.trans (memB.trans mem))⟩
  simpa only [prepareTrace, List.append_assoc] using prefixRun.append (ctx.append (offset.append first))

end Discv5.ChallengeFind.ARM64
