import Proofs.Discv5OwnedKeyARM64Loans

namespace Discv5.OwnedKey.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)

set_option maxRecDepth 4096

def event (base : Address) (i : Site) : Access := ⟨sitePC base i, none, none⟩

def prepareTrace (s : State) : List Access :=
  setupTrace s ++ [event s.pc 7, event s.pc 8, event s.pc 9, event s.pc 10]

structure LoopState (initial s : State) (site : Site) (index remaining : Nat) : Prop where
  cursor : Cursor initial site s
  key : s.readReg64 (.gpr 19) = ARM64.key initial
  length : s.readReg64 (.gpr 20) = keyLength initial
  row : s.readReg64 (.gpr 21) = rowAddress initial index
  count : s.readReg64 (.gpr 22) = BitVec.ofNat 64 remaining

theorem LoopState.transfer {initial s t : State} {i j : Site} {index remaining : Nat}
    (state : LoopState initial s i index remaining) (cursor : Cursor initial j t)
    (preserve : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 22 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) :
    LoopState initial t j index remaining :=
  ⟨cursor, (preserve 19 (by decide) (by decide)).trans state.key,
    (preserve 20 (by decide) (by decide)).trans state.length,
    (preserve 21 (by decide) (by decide)).trans state.row,
    (preserve 22 (by decide) (by decide)).trans state.count⟩

theorem prepare {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ LoopState s t 11 0 6 := by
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
  obtain ⟨move7, c8⟩ := firstCursor.moveAt (j := 8) entry 19 0 (by decide) (by decide) rfl rfl
  obtain ⟨move8, c9⟩ := c8.moveAt (j := 9) entry 20 1 (by decide) (by decide) rfl rfl
  obtain ⟨adr, c10⟩ := c9.adrAt (j := 10) entry 21 92 (by decide) rfl rfl
  obtain ⟨count, c11⟩ := c10.constantAt (j := 11) entry 22 6 (by decide) (by decide) rfl rfl
  have row : sitePC s.pc 9 + 92#64 = rowAddress s 0 := by
    unfold rowAddress
    rw [show BitVec.ofNat 64 (2 * 0) = 0#64 from rfl, BitVec.add_zero, metadata_base]
    change s.pc + 36#64 + 92#64 = s.pc + 128#64
    rw [BitVec.add_assoc]
    rfl
  refine ⟨_, (setup entry).append (move7.append (move8.append (adr.append count))), c11, rfl, rfl, ?_, rfl⟩
  exact row

end Discv5.OwnedKey.ARM64
