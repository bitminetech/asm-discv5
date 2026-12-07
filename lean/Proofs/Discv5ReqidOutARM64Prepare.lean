import Proofs.Discv5ReqidOutARM64Memory
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ReqidOut.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)

set_option maxRecDepth 4096

def prepareTrace (s : State) : List Access :=
  setupTrace s ++ [⟨sitePC s.pc 7, none, none⟩, ⟨sitePC s.pc 8, none, none⟩,
    ⟨sitePC s.pc 9, none, none⟩, ⟨sitePC s.pc 10, none, none⟩,
    ⟨sitePC s.pc 11, some (lengthAddress s, 8), none⟩]

structure Arguments (initial current : State) : Prop where
  dest : current.readReg64 .x0 = destination initial
  src : current.readReg64 .x1 = source initial
  len : current.readReg64 .x2 = length initial

theorem prepare {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ Cursor s 12 t ∧ Arguments s t := by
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
  obtain ⟨constant, c9⟩ := c8.constantAt (j := 9) entry 0 0x2b08 (by decide) (by decide) rfl rfl
  let t8 := writeAt first 28 (scratch s) (sitePC s.pc 8)
  let t9 := writeAt t8 0 0x2b08 (sitePC s.pc 9)
  have cur9 : Cursor s 9 t9 := c9
  have addEffect : (program s.pc).evalInst instructions[9]! t9 =
      writeAt t9 0 (destination s) (sitePC s.pc 10) := by
    change (Discv5.Action.ARM64.program s.pc).evalInst
      (.addSubShift .W64 .ADD .x0 (.gpr 28) .x0 .LSL 0) t9 = _
    rw [Discv5.Action.ARM64.add_gpr]
    change writeAt t9 0 (t9.readReg64 (.gpr 28) + t9.readReg64 (.gpr 0)) (t9.pc + 4#64) = _
    have r28 : t9.readReg64 (.gpr 28) = scratch s := rfl
    have r0 : t9.readReg64 (.gpr 0) = 0x2b08 := rfl
    rw [r28, r0, cur9.pc, site_add s.pc 9 10 4#64 rfl]
    rfl
  have addObs : observe t9 instructions[9]! = (⟨sitePC s.pc 9, none, none⟩ : Access) := by
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cur9.pc
  obtain ⟨addDest, c10⟩ := cur9.write (j := 10) entry 0 (destination s) (by decide) addEffect addObs
  obtain ⟨addSrc, c11⟩ := c10.addAt (j := 11) entry 1 28 0x40 (by decide) (by decide) rfl rfl
  let t10 := writeAt t9 0 (destination s) (sitePC s.pc 10)
  let t11 := writeAt t10 1 (source s) (sitePC s.pc 11)
  have cur11 : Cursor s 11 t11 := c11
  have readable : t11.mem.canRead (lengthAddress s) 8 = true := by
    rw [cur11.mem]
    exact (length_spill entry).1
  obtain ⟨load, c12⟩ := cur11.loadWordAt (j := 12) entry 2 28 0x48 (lengthAddress s)
    (by decide) (by decide) rfl readable rfl rfl
  let t := writeAt t11 2 (t11.mem.read64 (lengthAddress s)) (sitePC s.pc 12)
  have len : t.readReg64 .x2 = length s := by
    change (writeAt t11 2 (t11.mem.read64 (lengthAddress s)) (sitePC s.pc 12)).readReg64 (.gpr 2) = _
    rw [write_same _ _ _ _ (by decide), cur11.mem]
    exact (length_spill entry).2
  exact ⟨t, (setup entry).append (move7.append (constant.append (addDest.append
    (addSrc.append load)))), c12, rfl, rfl, len⟩

end Discv5.ReqidOut.ARM64
