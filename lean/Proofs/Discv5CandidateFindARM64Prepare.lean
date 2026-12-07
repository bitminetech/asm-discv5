import Proofs.Discv5CandidateFindARM64Step
import Proofs.Discv5NodeCountARM64Round
import Proofs.Discv5CandidateFindARM64Loans

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

def event (base : Address) (i : Site) : Access := ⟨sitePC base i, none, none⟩

def prepareTrace (s : State) : List Access :=
  setupTrace s ++ [event s.pc 7, event s.pc 8, event s.pc 9]

structure LoopState (initial s : State) (site : Site) (index : Nat) : Prop where
  cursor : Cursor initial site s
  lookupReg : s.readReg64 (.gpr 19) = lookup initial
  needleReg : s.readReg64 (.gpr 20) = needle initial
  indexReg : s.readReg64 (.gpr 21) = BitVec.ofNat 64 index

theorem prepare {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ LoopState s t 10 0 := by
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
  let t8 := writeAt first 19 (first.readReg64 .x0) (sitePC s.pc 8)
  let t9 := writeAt t8 20 (t8.readReg64 .x1) (sitePC s.pc 9)
  let t10 := writeAt t9 21 0 (sitePC s.pc 10)
  have move8 := firstCursor.moveAt (j := 8) entry 19 0 (by decide) (by decide) rfl rfl
  have c8 : Cursor s 8 t8 := move8.2
  have move9 := c8.moveAt (j := 9) entry 20 1 (by decide) (by decide) rfl rfl
  have c9 : Cursor s 9 t9 := move9.2
  have zero := c9.constantAt (j := 10) entry 21 0 (by decide) (by decide) rfl rfl
  refine ⟨t10, (setup entry).append (move8.1.append (move9.1.append zero.1)), zero.2, ?_, ?_, ?_⟩
  · simp [t10, t9, t8, Discv5.Model.NodeCount.ARM64.write_read]
    rfl
  · simp [t10, t9, t8, Discv5.Model.NodeCount.ARM64.write_read]
    rfl
  · exact write_same t9 21 _ _ (by decide)

end Discv5.CandidateFind.ARM64
