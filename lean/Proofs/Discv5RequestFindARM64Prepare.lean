import Proofs.Discv5RequestFindARM64Step
import Proofs.Discv5RequestFindARM64Loans

namespace Discv5.RequestFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

def event (base : Address) (i : Site) : Access := ⟨sitePC base i, none, none⟩

def prepareTrace (s : State) : List Access :=
  setupTrace s ++ [event s.pc 7, event s.pc 8, ⟨sitePC s.pc 9, some (context s, 8), none⟩,
    event s.pc 10, event s.pc 11, event s.pc 12, event s.pc 13, event s.pc 14, event s.pc 15]

structure LoopState (initial s : State) (site : Site) (index count : Nat) : Prop where
  cursor : Cursor initial site s
  needle : s.readReg64 (.gpr 19) = ARM64.needle initial
  slot : s.readReg64 (.gpr 20) = slotAddress (table initial) index
  count : s.readReg64 (.gpr 21) = BitVec.ofNat 64 count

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

theorem prepare {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ LoopState s t 16 0 slotCount := by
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
  have contextAddress : t9.readReg64 (.gpr 28) + 8#64 = context s := by
    unfold t9
    rw [write_other _ _ _ _ _ (by decide)]
    unfold t8
    rw [write_same _ _ _ _ (by decide)]
    rfl
  have readable : t9.mem.canRead (context s) 8 = true := by
    rw [c9.mem]
    exact (context_spill entry).1
  let t10 := writeAt t9 9 (t9.mem.read64 (context s)) (sitePC s.pc 10)
  have load := c9.loadWordAt (j := 10) entry 9 28 8 (context s) (by decide) (by decide) contextAddress readable rfl rfl
  have c10 : Cursor s 10 t10 := load.2
  let t11 := writeAt t10 10 0x8eb0 (sitePC s.pc 11)
  let t12 := writeAt t11 10 0x38eb0 (sitePC s.pc 12)
  let t13 := writeAt t12 10 0x38eb0 (sitePC s.pc 13)
  let t14 := writeAt t13 10 0x38eb0 (sitePC s.pc 14)
  have movz := c10.constantAt (j := 11) entry 10 0x8eb0 (by decide) (by decide) rfl rfl
  have c11 : Cursor s 11 t11 := movz.2
  have movk1 := keepPiece entry 11 12 c11 0x8eb0 0x38eb0 3 16 rfl rfl rfl rfl
  have c12 : Cursor s 12 t12 := movk1.2
  have movk2 := keepPiece entry 12 13 c12 0x38eb0 0x38eb0 0 32 rfl rfl rfl rfl
  have c13 : Cursor s 13 t13 := movk2.2
  have movk3 := keepPiece entry 13 14 c13 0x38eb0 0x38eb0 0 48 rfl rfl rfl rfl
  have c14 : Cursor s 14 t14 := movk3.2
  have stateWord : t14.readReg64 (.gpr 9) = s.mem.read64 (context s) := by
    unfold t14 t13 t12 t11 t10
    rw [write_other _ _ _ _ _ (by decide), write_other _ _ _ _ _ (by decide),
      write_other _ _ _ _ _ (by decide), write_other _ _ _ _ _ (by decide),
      write_same _ _ _ _ (by decide), c9.mem]
    exact (context_spill entry).2
  let t15 := writeAt t14 20 (table s) (sitePC s.pc 15)
  have addition := addTable entry c14 stateWord rfl
  have c15 : Cursor s 15 t15 := addition.2
  let t16 := writeAt t15 21 32 (sitePC s.pc 16)
  have count := c15.constantAt (j := 16) entry 21 32 (by decide) (by decide) rfl rfl
  have c16 : Cursor s 16 t16 := count.2
  refine ⟨t16, (setup entry).append (((move8.1.append move9.1).append load.1).append
    ((((movz.1.append movk1.1).append movk2.1).append movk3.1).append (addition.1.append count.1))),
    c16, rfl, ?_, rfl⟩
  change table s = table s + 0#64
  exact (BitVec.add_zero _).symm

where
  addTable {s t : State} (entry : Entry s) (cursor : Cursor s 14 t)
      (value9 : t.readReg64 (.gpr 9) = s.mem.read64 (context s))
      (value10 : t.readReg64 (.gpr 10) = BitVec.ofNat 64 requestsOffset) :
      let u := writeAt t 20 (table s) (sitePC s.pc 15)
      Replay s.pc (returnPC s) t [event s.pc 14] u ∧ Cursor s 15 u := by
    apply cursor.write entry 20 _ (by decide)
    · change execInstWithSvc noSyscalls (.addSubShift .W64 .ADD (.gpr 20) (.gpr 9) (.gpr 10) .LSL 0) t = _
      have flags : (evalAddSub .W64 .ADD (t.readReg64 (.gpr 9)) (t.readReg64 (.gpr 10)) none).2 = none := rfl
      simp only [execInstWithSvc, execAddSubShift, shiftVal, shift64, show (0 : Nat) % 64 = 0 from rfl,
        BitVec.shiftLeft_zero, State.readReg]
      rw [Discv5.Model.Closer.ARM64.add_exact, flags, value9, value10]
      have h : t.pc + 4#64 = sitePC s.pc 15 := cursor.pc.symm ▸ site_add s.pc 14 15 4#64 rfl
      change writeAt t 20 (table s) (t.pc + 4#64) = _
      rw [h]
    · exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

end Discv5.RequestFind.ARM64
