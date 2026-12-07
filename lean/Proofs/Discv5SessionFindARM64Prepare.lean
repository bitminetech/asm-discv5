import Proofs.Discv5SessionFindARM64Step
import Proofs.Discv5SessionFindARM64Loans

namespace Discv5.SessionFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

def event (base : Address) (i : Site) : Access := ⟨sitePC base i, none, none⟩

def prepareTrace (s : State) : List Access :=
  setupTrace s ++ [event s.pc 7, event s.pc 8, event s.pc 9, ⟨sitePC s.pc 10, some (context s, 8), none⟩,
    event s.pc 11, event s.pc 12, event s.pc 13, event s.pc 14, event s.pc 15, event s.pc 16]

structure LoopState (initial s : State) (site : Site) (index count : Nat) : Prop where
  cursor : Cursor initial site s
  needle : s.readReg64 (.gpr 19) = ARM64.needle initial
  endpoint : s.readReg64 (.gpr 20) = ARM64.endpoint initial
  slot : s.readReg64 (.gpr 21) = slotAddress (table initial) index
  count : s.readReg64 (.gpr 22) = BitVec.ofNat 64 count

private theorem keepPiece (entry : Entry initial) (i j : Site) (cursor : Cursor initial i s)
    (before after : Address) (part : BitVec 16) (shift : Nat)
    (code : instructions[i.val]! = .moveWide .W64 .MOVK (.gpr 9) part shift)
    (atReg : s.readReg64 (.gpr 9) = before)
    (value : (before &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift) = after)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s 9 after (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  apply cursor.write entry 9 _ (by decide)
  · rw [code]
    change writeAt s 9
        ((s.readReg64 (.gpr 9) &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift))
        (s.pc + 4#64) = _
    rw [atReg, value, cursor.pc, site_add _ i j _ next]
  · rw [code]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc

def contextTrace (s : State) : List Access :=
  setupTrace s ++ [event s.pc 7, event s.pc 8, event s.pc 9,
    ⟨sitePC s.pc 10, some (context s, 8), none⟩]

theorem prepare_context {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (contextTrace s) t ∧ Cursor s 11 t ∧
      t.readReg64 (.gpr 19) = needle s ∧ t.readReg64 (.gpr 20) = endpoint s ∧
      t.readReg64 (.gpr 21) = s.mem.read64 (context s) := by
  let first := pushed s 6
  have firstCursor : Cursor s 7 first := by
    have stackBase : (Discv5.Bucket.ARM64.stack s).base = (stack s).base := rfl
    have memory : first.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base
        (Discv5.Bucket.ARM64.savedBytes s 6) := rfl
    have sp : first.sp = (Discv5.Bucket.ARM64.stack s).base := rfl
    have pc : first.pc = sitePC s.pc 7 := rfl
    rw [stackBase] at memory sp
    have running : first.status = .Running := by
      change s.status = .Running
      exact entry.running
    have stored : first.mem = spilled s := by
      unfold spilled
      exact memory
    refine ⟨pc, running, stored, sp, ?_⟩
    refine ⟨?_, ?_⟩
    · unfold first pushed ambient
      rfl
    · intro r keep
      have avoid (h : r = 29#5) : False := by
        subst r
        contradiction
      by_cases zr : r = 31#5
      · subst r
        rfl
      · have neqZero : (r == 31#5) = false := beq_eq_false_iff_ne.mpr zr
        simp only [first, pushed, State.readReg64, State.setPC, State.setMem, State.writeReg64,
          RegFile.read, RegFile.write, neqZero, Bool.false_eq_true, if_false]
        simp
        intro bad
        exact (avoid bad).elim
  let t8 := writeAt first 28 (first.readReg64 .x0) (sitePC s.pc 8)
  let t9 := writeAt t8 19 (t8.readReg64 .x1) (sitePC s.pc 9)
  have move8 := firstCursor.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  have c8 : Cursor s 8 t8 := move8.2
  have move9 := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  have c9 : Cursor s 9 t9 := move9.2
  let t10 := writeAt t9 20 (t9.readReg64 .x2) (sitePC s.pc 10)
  have move10 := c9.moveAt (j := 10) entry 20 2 (by decide) (by decide) rfl rfl
  have c10 : Cursor s 10 t10 := move10.2
  have contextAddress : t10.readReg64 (.gpr 28) + 8#64 = context s := by
    unfold t10 t9 t8
    rw [write_other _ _ _ _ _ (by decide), write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide)]
    rfl
  have readable : t10.mem.canRead (context s) 8 = true := by
    rw [c10.mem]
    exact (context_spill entry).1
  let t11 := writeAt t10 21 (t10.mem.read64 (context s)) (sitePC s.pc 11)
  have load := c10.loadWordAt (j := 11) entry 21 28 8 (context s) (by decide) (by decide) contextAddress readable rfl rfl
  have c11 : Cursor s 11 t11 := load.2
  refine ⟨t11, (setup entry).append (move8.1.append (move9.1.append (move10.1.append load.1))), c11, rfl, rfl, ?_⟩
  rw [write_same _ _ _ _ (by decide), c10.mem]
  exact (context_spill entry).2

def offsetTrace (base : Address) : List Access :=
  [event base 11, event base 12, event base 13, event base 14]

theorem prepare_offset {s start : State} (entry : Entry s) (c11 : Cursor s 11 start) :
    ∃ t, Replay s.pc (returnPC s) start (offsetTrace s.pc) t ∧ Cursor s 15 t ∧
      t.readReg64 (.gpr 9) = BitVec.ofNat 64 sessionsOffset ∧
      ∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = start.readReg64 (.gpr r) := by
  let t11 := start
  let t12 := writeAt t11 9 0xdb0 (sitePC s.pc 12)
  let t13 := writeAt t12 9 0x30db0 (sitePC s.pc 13)
  let t14 := writeAt t13 9 0x30db0 (sitePC s.pc 14)
  let t15 := writeAt t14 9 0x30db0 (sitePC s.pc 15)
  have movz := c11.constantAt (j := 12) entry 9 0xdb0 (by decide) (by decide) rfl rfl
  have c12 : Cursor s 12 t12 := movz.2
  have movk1 := keepPiece entry 12 13 c12 0xdb0 0x30db0 3 16 rfl rfl rfl rfl
  have c13 : Cursor s 13 t13 := movk1.2
  have movk2 := keepPiece entry 13 14 c13 0x30db0 0x30db0 0 32 rfl rfl rfl rfl
  have c14 : Cursor s 14 t14 := movk2.2
  have movk3 := keepPiece entry 14 15 c14 0x30db0 0x30db0 0 48 rfl rfl rfl rfl
  have c15 : Cursor s 15 t15 := movk3.2
  refine ⟨t15, movz.1.append (movk1.1.append (movk2.1.append movk3.1)), c15, ?_, ?_⟩
  · exact write_same _ _ _ _ (by decide)
  · intro r outside
    exact (write_other t14 9 r 0x30db0 (sitePC s.pc 15) outside).trans
      ((write_other t13 9 r 0x30db0 (sitePC s.pc 14) outside).trans
      ((write_other t12 9 r 0x30db0 (sitePC s.pc 13) outside).trans
        (write_other t11 9 r 0xdb0 (sitePC s.pc 12) outside)))

theorem prepare {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ LoopState s t 17 0 slotCount := by
  obtain ⟨t11, prefixRun, c11, need, ep, word⟩ := prepare_context entry
  obtain ⟨t15, offsets, c15, constant, keeps⟩ := prepare_offset entry c11
  have stateWord : t15.readReg64 (.gpr 21) = s.mem.read64 (context s) :=
    (keeps 21 (by decide)).trans word
  let t16 := writeAt t15 21 (table s) (sitePC s.pc 16)
  have addition : Replay s.pc (returnPC s) t15 [event s.pc 15] t16 ∧ Cursor s 16 t16 := by
    apply c15.write entry 21 _ (by decide)
    · change execInstWithSvc noSyscalls (.addSubShift .W64 .ADD (.gpr 21) (.gpr 21) (.gpr 9) .LSL 0) t15 = _
      have flags : (evalAddSub .W64 .ADD (t15.readReg64 (.gpr 21)) (t15.readReg64 (.gpr 9)) none).2 = none := rfl
      simp only [execInstWithSvc, execAddSubShift, shiftVal, shift64, show (0 : Nat) % 64 = 0 from rfl,
        BitVec.shiftLeft_zero, State.readReg]
      rw [Discv5.Model.Closer.ARM64.add_exact, flags, stateWord]
      have here : t15.pc + 4#64 = sitePC s.pc 16 := c15.pc.symm ▸ site_add s.pc 15 16 4#64 rfl
      change writeAt t15 21 (s.mem.read64 (context s) + t15.readReg64 (.gpr 9)) (t15.pc + 4#64) = _
      rw [here, constant]
      rfl
    · exact congrArg (fun ip => (⟨ip, none, none⟩ : Access)) c15.pc
  let t17 := writeAt t16 22 256 (sitePC s.pc 17)
  have count := addition.2.constantAt (j := 17) entry 22 256 (by decide) (by decide) rfl rfl
  have retains (r : BitVec 5) (not21 : r ≠ 21#5) (not22 : r ≠ 22#5) :
      t17.readReg64 (.gpr r) = t15.readReg64 (.gpr r) :=
    (write_other t16 22 r 256 (sitePC s.pc 17) not22).trans
      (write_other t15 21 r (table s) (sitePC s.pc 16) not21)
  have path := prefixRun.append (offsets.append (addition.1.append count.1))
  refine ⟨t17, ?_, count.2,
    (retains 19 (by decide) (by decide)).trans ((keeps 19 (by decide)).trans need),
    (retains 20 (by decide) (by decide)).trans ((keeps 20 (by decide)).trans ep), ?_, ?_⟩
  · simpa only [prepareTrace, contextTrace, offsetTrace, List.append_assoc] using path
  · unfold t17 t16
    rw [write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide)]
    change table s = table s + 0#64
    exact (BitVec.add_zero _).symm
  · exact write_same _ _ _ _ (by decide)

end Discv5.SessionFind.ARM64
