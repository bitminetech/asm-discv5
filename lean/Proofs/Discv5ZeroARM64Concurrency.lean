import Proofs.Discv5ZeroARM64Replay
import Proofs.Discv5ZeroARM64Trace
import Requirements.Discv5ZeroARM64

namespace Discv5.Zero.ARM64

open Arm64

private theorem patch_allPerm (m : Arm64.Memory) (a p : Addr) (b : BitVec 8)
    (test : Option Perm → Bool) (width : Nat) :
    (m.write8 a b).allPerm test p width = m.allPerm test p width := by
  induction width generalizing p with
  | zero => rfl
  | succ width ih =>
    simp only [Memory.allPerm, Discv5.StoreBE.ARM64.write8_perm, ih]

private theorem fetch_patch (base : Addr) (s : State) (peer : Addr) (byte : BitVec 8)
    (separate : ∀ j < 4, s.pc + BitVec.ofNat 64 j ≠ peer) :
    (program base).fetchMem (patch s peer byte).mem (patch s peer byte).pc =
      (program base).fetchMem s.mem s.pc := by
  have cell (j : Nat) (hj : j < 4) :
      (patch s peer byte).mem.cells (s.pc + BitVec.ofNat 64 j) = s.mem.cells (s.pc + BitVec.ofNat 64 j) :=
    by simp [patch, State.setMem, Memory.write8, separate j hj]
  have fetchWord : (patch s peer byte).mem.read32 s.pc = s.mem.read32 s.pc := by
    simp only [Memory.read32, Memory.read8]
    rw [cell 0 (by decide), cell 1 (by decide), cell 2 (by decide), cell 3 (by decide)]
  have exec : (patch s peer byte).mem.canExec s.pc 4 = s.mem.canExec s.pc 4 :=
    patch_allPerm s.mem peer s.pc byte (·.x) 4
  change (program base).fetchMem (patch s peer byte).mem s.pc = _
  simp only [Program.fetchMem, exec, fetchWord]

private theorem observed_patch (s : State) (a : Addr) (b : BitVec 8) (i : Instr) :
    observe (patch s a b) i = observe s i := by
  unfold observe
  split <;> rfl

private theorem observed_instruction (s : State) (i : Instr) : (observe s i).instruction = i := by
  unfold observe
  split <;> rfl

private theorem observed_pc (s : State) (i : Instr) : (observe s i).pc = s.pc := by
  unfold observe
  split <;> rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
private theorem exec_patch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (i : Instr) (allowed : i ∈ instructions) (separate : PeerDisjoint a (observe s i)) :
    (program base).evalInst i (patch s a b) = patch ((program base).evalInst i s) a b := by
  have writable (w : Nat) :
      (patch s a b).mem.canWrite (s.readReg64 .x0) w = s.mem.canWrite (s.readReg64 .x0) w :=
    patch_allPerm s.mem a (s.readReg64 .x0) b _ w
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · change (if ConditionHolds .CC s.pstate then _ else _) =
      patch (if ConditionHolds .CC s.pstate then s.setPC (s.pc + 16) else s.advancePC) a b
    split <;> rfl
  · cases granted : s.mem.canWrite (s.readReg64 .x0) 8
    · change (if !(patch s a b).mem.canWrite (s.readReg64 .x0) 8 then _ else _) =
        patch (if !s.mem.canWrite (s.readReg64 .x0) 8 then _ else _) a b
      rw [writable, granted]
      rfl
    · have grantedPatch : (patch s a b).mem.canWrite ((patch s a b).readReg64 .x0) 8 = true :=
        (writable 8).trans granted
      rw [writeWord_effect base _ grantedPatch, writeWord_effect base s granted]
      have commute : fill (s.mem.write8 a b) (s.readReg64 .x0) 8 =
          (fill s.mem (s.readReg64 .x0) 8).write8 a b :=
        Discv5.StoreBE.ARM64.writeBytes_commute_patch s.mem (s.readReg64 .x0) a (List.replicate 8 0) b
          (fun j within => (separate.2 _ _ rfl j (by simpa using within)).symm)
      change ((((s.setMem (fill (s.mem.write8 a b) (s.readReg64 .x0) 8)).writeReg64 .x0
        (s.readReg64 .x0 + 8)).advancePC)) = _
      exact congrArg (fun mem => ((s.setMem mem).writeReg64 .x0 (s.readReg64 .x0 + 8)).advancePC) commute
  · rw [subEight_effect base (patch s a b), subEight_effect base s]
    rfl
  · rw [wordBack_effect base (patch s a b), wordBack_effect base s]
    rfl
  · rw [branchByte_effect base (patch s a b), branchByte_effect base s]
    by_cases zero : s.readReg64 .x1 = 0
    · have same : (patch s a b).readReg64 .x1 = 0 := zero
      rw [if_pos same, if_pos zero]
      rfl
    · have same : (patch s a b).readReg64 .x1 ≠ 0 := zero
      rw [if_neg same, if_neg zero]
      rfl
  · cases granted : s.mem.canWrite (s.readReg64 .x0) 1
    · change (if !(patch s a b).mem.canWrite (s.readReg64 .x0) 1 then _ else _) =
        patch (if !s.mem.canWrite (s.readReg64 .x0) 1 then _ else _) a b
      rw [writable, granted]
      rfl
    · have grantedPatch : (patch s a b).mem.canWrite ((patch s a b).readReg64 .x0) 1 = true :=
        (writable 1).trans granted
      rw [writeByte_effect base _ grantedPatch, writeByte_effect base s granted]
      have noAlias : a ≠ s.readReg64 .x0 := by
        have := (separate.2 _ _ rfl 0 (by decide)).symm
        simpa using this
      change (((s.setMem ((s.mem.write8 a b).write8 (s.readReg64 .x0) 0)).writeReg64 .x0
        (s.readReg64 .x0 + 1)).advancePC) = _
      rw [Discv5.StoreBE.ARM64.write8_commute _ _ _ _ _ noAlias]
      rfl
  · rw [subOne_effect base (patch s a b), subOne_effect base s]
    rfl
  · rw [byteBack_effect base (patch s a b), byteBack_effect base s]
    rfl
  · rw [ret_effect base (patch s a b), ret_effect base s]
    rfl

theorem replay_patch {base link a : Addr} {s t : State} {trace : List Observation} (b : BitVec 8)
    (run : Replay base link s trace t)
    (separateTrace : ∀ event ∈ trace, event.instruction ∈ instructions ∧ PeerDisjoint a event) :
    Replay base link (patch s a b) trace (patch t a b) := by
  induction run with
  | done => exact .done _
  | @next s t i trail running first fetched _ ih =>
    have ⟨allowed, separate⟩ := separateTrace (observe s i) (by simp)
    rw [observed_instruction] at allowed
    have fetchSeparate (j : Nat) (hj : j < 4) : s.pc + BitVec.ofNat 64 j ≠ a := by
      simpa only [observed_pc] using separate.1 j hj
    have fetchPatched := (fetch_patch base s a b fetchSeparate).trans fetched
    have tail := ih (fun event seen => separateTrace event (List.mem_cons_of_mem _ seen))
    rw [← exec_patch base s a b i allowed separate] at tail
    have step := Replay.next (s := patch s a b) running first fetchPatched tail
    simpa only [observed_patch] using step

end Discv5.Zero.ARM64
