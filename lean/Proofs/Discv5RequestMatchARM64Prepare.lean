import Proofs.Discv5RequestMatchARM64Step
import Proofs.Discv5RequestMatchARM64Loans

namespace Discv5.RequestMatch.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def event (base : Address) (i : Site) : Access := ⟨sitePC base i, none, none⟩

def prepareTrace (s : State) : List Access :=
  setupTrace s ++ [event s.pc 7, event s.pc 8, event s.pc 9, event s.pc 10,
    ⟨sitePC s.pc 11, some (context s, 8), none⟩, event s.pc 12, event s.pc 13, event s.pc 14,
    event s.pc 15, event s.pc 16, event s.pc 17]

structure LoopState (initial s : State) (site : Site) (index count : Nat) : Prop where
  cursor : Cursor initial site s
  needle : s.readReg64 (.gpr 19) = nodeId initial
  requestId : s.readReg64 (.gpr 20) = initial.readReg64 .x2
  kind : s.readReg64 (.gpr 21) = initial.readReg64 .x3
  scratch : s.readReg64 (.gpr 28) = initial.readReg64 .x0
  slot : s.readReg64 (.gpr 22) = slotAddress (table initial) index
  count : s.readReg64 (.gpr 23) = BitVec.ofNat 64 count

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
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ LoopState s t 18 0 slotCount := by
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
  obtain ⟨move7, c8⟩ := firstCursor.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  obtain ⟨move8, c9⟩ := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  obtain ⟨move9, c10⟩ := c9.moveAt (j := 10) entry 20 2 (by decide) (by decide) rfl rfl
  obtain ⟨move10, c11⟩ := c10.moveAt (j := 11) entry 21 3 (by decide) (by decide) rfl rfl
  let t8 := writeAt first 28 (first.readReg64 .x0) (sitePC s.pc 8)
  let t9 := writeAt t8 19 (first.readReg64 .x1) (sitePC s.pc 9)
  let t10 := writeAt t9 20 (first.readReg64 .x2) (sitePC s.pc 10)
  let t11 := writeAt t10 21 (first.readReg64 .x3) (sitePC s.pc 11)
  have at11 : Cursor s 11 t11 := c11
  have readable : t11.mem.canRead (context s) 8 = true := by
    rw [at11.mem]
    exact (context_spill entry).1
  obtain ⟨load, c12⟩ := at11.loadWordAt (j := 12) entry 9 28 8 (context s) (by decide) (by decide) rfl readable rfl rfl
  obtain ⟨movz, c13⟩ := c12.constantAt (j := 13) entry 10 0x8eb0 (by decide) (by decide) rfl rfl
  obtain ⟨movk1, c14⟩ := keepPiece entry 13 14 c13 0x8eb0 0x38eb0 3 16 rfl rfl rfl rfl
  obtain ⟨movk2, c15⟩ := keepPiece entry 14 15 c14 0x38eb0 0x38eb0 0 32 rfl rfl rfl rfl
  obtain ⟨movk3, c16⟩ := keepPiece entry 15 16 c15 0x38eb0 0x38eb0 0 48 rfl rfl rfl rfl
  let t12 := writeAt t11 9 (t11.mem.read64 (context s)) (sitePC s.pc 12)
  let t13 := writeAt t12 10 0x8eb0 (sitePC s.pc 13)
  let t14 := writeAt t13 10 0x38eb0 (sitePC s.pc 14)
  let t15 := writeAt t14 10 0x38eb0 (sitePC s.pc 15)
  let t16 := writeAt t15 10 0x38eb0 (sitePC s.pc 16)
  have w : t16.readReg64 (.gpr 9) = s.mem.read64 (context s) := by
    unfold t16 t15 t14 t13 t12
    rw [write_other _ _ _ _ _ (by decide), write_other _ _ _ _ _ (by decide),
      write_other _ _ _ _ _ (by decide), write_other _ _ _ _ _ (by decide),
      write_same _ _ _ _ (by decide), at11.mem]
    exact (context_spill entry).2
  have at16 : Cursor s 16 t16 := c16
  obtain ⟨add, c17⟩ := addTable entry at16 w rfl
  obtain ⟨count, c18⟩ := c17.constantAt (j := 18) entry 23 32 (by decide) (by decide) rfl rfl
  have handoff := (add.append count)
  have tableBytes := movz.append (movk1.append (movk2.append (movk3.append handoff)))
  have arguments := move7.append (move8.append (move9.append move10))
  have path := (setup entry).append (arguments.append (load.append tableBytes))
  refine ⟨_, path, c18, rfl, rfl, rfl, rfl, ?_, rfl⟩
  change table s = table s + 0#64
  exact (BitVec.add_zero _).symm

where
  addTable {s t : State} (entry : Entry s) (cursor : Cursor s 16 t)
      (value9 : t.readReg64 (.gpr 9) = s.mem.read64 (context s))
      (value10 : t.readReg64 (.gpr 10) = BitVec.ofNat 64 requestsOffset) :
      let u := writeAt t 22 (table s) (sitePC s.pc 17)
      Replay s.pc (returnPC s) t [event s.pc 16] u ∧ Cursor s 17 u := by
    apply cursor.write entry 22 _ (by decide)
    · change execInstWithSvc noSyscalls (.addSubShift .W64 .ADD (.gpr 22) (.gpr 9) (.gpr 10) .LSL 0) t = _
      have flags : (evalAddSub .W64 .ADD (t.readReg64 (.gpr 9)) (t.readReg64 (.gpr 10)) none).2 = none := rfl
      simp only [execInstWithSvc, execAddSubShift, shiftVal, shift64, show (0 : Nat) % 64 = 0 from rfl,
        BitVec.shiftLeft_zero, State.readReg]
      rw [Discv5.Model.Closer.ARM64.add_exact, flags, value9, value10]
      have h : t.pc + 4#64 = sitePC s.pc 17 := cursor.pc.symm ▸ site_add s.pc 16 17 4#64 rfl
      change writeAt t 22 (table s) (t.pc + 4#64) = _
      rw [h]
    · exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

end Discv5.RequestMatch.ARM64
