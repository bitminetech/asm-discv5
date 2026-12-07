import Proofs.Discv5NodeFindARM64Step
import Proofs.Discv5NodeFindARM64Loans

namespace Discv5.NodeFind.ARM64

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
    event s.pc 10, event s.pc 11]

structure LoopState (initial s : State) (site : Site) (index count : Nat) : Prop where
  cursor : Cursor initial site s
  needle : s.readReg64 (.gpr 19) = ARM64.needle initial
  slot : s.readReg64 (.gpr 20) = slotAddress (table initial) index
  count : s.readReg64 (.gpr 21) = BitVec.ofNat 64 count

theorem prepare {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ LoopState s t 12 0 slotCount := by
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
  have stateWord : t10.readReg64 (.gpr 9) = s.mem.read64 (context s) := by
    unfold t10
    rw [write_same _ _ _ _ (by decide), c9.mem]
    exact (context_spill entry).2
  let t11 := writeAt t10 20 (t10.readReg64 (.gpr 9) + 2096#64) (sitePC s.pc 11)
  have addition := c10.addAt (j := 11) entry 20 9 2096 (by decide) (by decide) rfl rfl
  let t12 := writeAt t11 21 442 (sitePC s.pc 12)
  have remaining := addition.2.constantAt (j := 12) entry 21 442 (by decide) (by decide) rfl rfl
  refine ⟨t12, (setup entry).append (((move8.1.append move9.1).append load.1).append
    (addition.1.append remaining.1)), remaining.2, rfl, ?_, rfl⟩
  change t11.readReg64 (.gpr 20) = table s + 0#64
  rw [write_same _ _ _ _ (by decide), stateWord, BitVec.add_zero]
  rfl

end Discv5.NodeFind.ARM64
