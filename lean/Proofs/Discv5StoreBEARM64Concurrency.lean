import Proofs.Discv5StoreBEARM64Contract

namespace Discv5.StoreBE.ARM64
open Arm64

private abbrev PatchAddress := BitVec 64

def patchState (s : State) (a : PatchAddress) (b : BitVec 8) : State :=
  s.setMem (s.mem.write8 a b)

private theorem write8_allPerm (m : Memory) (a p : PatchAddress) (b : BitVec 8)
    (perm : Option Perm → Bool) (n : Nat) :
    (m.write8 a b).allPerm perm p n = m.allPerm perm p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, write8_perm, ih]

private theorem write8_read32 (m : Memory) (a p : PatchAddress) (b : BitVec 8)
    (stable : ∀ j, j < 4 → p + BitVec.ofNat 64 j ≠ a) :
    (m.write8 a b).read32 p = m.read32 p := by
  have cell (j : Nat) (inWord : j < 4) :
      (m.write8 a b).cells (p + BitVec.ofNat 64 j) = m.cells (p + BitVec.ofNat 64 j) :=
    by simp [Memory.write8, stable j inWord]
  simp only [Memory.read32, Memory.read8]
  rw [cell 0 (by decide), cell 1 (by decide), cell 2 (by decide), cell 3 (by decide)]

private theorem fetch_patch (base : PatchAddress) (s : State) (a : PatchAddress) (b : BitVec 8)
    (stable : ∀ j, j < 4 → s.pc + BitVec.ofNat 64 j ≠ a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  change (program base).fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, Memory.canExec, write8_allPerm, write8_read32 _ a _ _ stable]
  rfl

private theorem writeOwner_patch (s : State) (a : PatchAddress) (b : BitVec 8) (inst : Instr) :
    observedWrite (patchState s a b) inst = observedWrite s inst := by
  unfold observedWrite
  split <;> rfl

private theorem observation_patch (base : PatchAddress) (s : State) (a : PatchAddress) (b : BitVec 8)
    (stable : ∀ j, j < 4 → s.pc + BitVec.ofNat 64 j ≠ a) :
    observation (program base) (patchState s a b) = observation (program base) s := by
  unfold observation
  rw [fetch_patch _ _ _ _ stable]
  have sameWrites : observedWrite (patchState s a b) = observedWrite s :=
    funext (writeOwner_patch s a b)
  rw [sameWrites]
  have read := write8_allPerm s.mem a s.pc b (·.x) 4
  have writable (p : PatchAddress) : (patchState s a b).mem.canWrite p 1 = s.mem.canWrite p 1 :=
    write8_allPerm s.mem a p b _ 1
  simp only [patchState, State.setMem, Memory.canExec, write8_allPerm]
  have unchanged : (fun p => (s.mem.write8 a b).canWrite p 1) = (fun p => s.mem.canWrite p 1) :=
    funext writable
  rw [unchanged]

private theorem patch_setPC (s : State) (a pc : PatchAddress) (b : BitVec 8) :
    (patchState s a b).setPC pc = patchState (s.setPC pc) a b := rfl

private theorem exec_patch (base : PatchAddress) (s : State) (a : PatchAddress) (b : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions)
    (noConflict : ∀ w, observedWrite s inst = some w → a ≠ w)
    (permission : ∀ w, observedWrite s inst = some w → s.mem.canWrite w 1 = true) :
    (program base).evalInst inst (patchState s a b) = patchState ((program base).evalInst inst s) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change _ = _
    rw [eval_initial, eval_initial]
    rfl
  · change (if (s.readReg64 .x3 == 0) then _ else _) =
      patchState (if (s.readReg64 .x3 == 0) then s.setPC (s.pc + 20#64) else s.advancePC) a b
    split <;> rfl
  · rw [eval_decrement, eval_decrement]
    rfl
  · rw [eval_shift, eval_shift]
    rfl
  · have writes : observedWrite s (.str .B8 .x4 (.PostIndex .x0 1)) = some (s.readReg64 .x0) := rfl
    have original := permission _ writes
    have foreign : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x0) 1 = true := by
      change (s.mem.write8 a b).canWrite (s.readReg64 .x0) 1 = true
      unfold Memory.canWrite at original ⊢
      rwa [write8_allPerm]
    rw [eval_store _ _ foreign, eval_store _ _ original]
    have commute := write8_commute s.mem a (s.readReg64 .x0) b
      ((s.readReg64 .x4).truncate 8) (noConflict _ writes)
    have pointer : (patchState s a b).readReg64 .x0 = s.readReg64 .x0 := rfl
    have value : (patchState s a b).readReg64 .x4 = s.readReg64 .x4 := rfl
    rw [pointer, value]
    simp only [patchState, State.setMem, State.writeReg64, State.advancePC]
    rw [commute]
  · exact patch_setPC s a (s.pc + (-16#64)) b
  · rfl

private theorem step_patch {base : PatchAddress} {s t : State} {a : PatchAddress} {b : BitVec 8}
    (step : Arm64.Step (program base) s t)
    (leaf : (observation (program base) s).leaf = true)
    (grant : (observation (program base) s).granted = true)
    (stable : ∀ j, j < 4 → s.pc + BitVec.ofNat 64 j ≠ a)
    (noConflict : ∀ w, (observation (program base) s).write = some w → a ≠ w) :
    Arm64.Step (program base) (patchState s a b) (patchState t a b) := by
  cases step with
  | @exec inst running decoded =>
    have allowed : inst ∈ instructions := by
      unfold observation at leaf
      rw [decoded] at leaf
      exact List.contains_iff_mem.mp leaf
    have writable (w : PatchAddress) (writes : observedWrite s inst = some w) : s.mem.canWrite w 1 = true := by
      unfold observation at grant
      rw [decoded] at grant
      have outputGrant := (Bool.and_eq_true_iff.mp grant).2
      change (observedWrite s inst).all (fun addr => s.mem.canWrite addr 1) = true at outputGrant
      rwa [writes] at outputGrant
    have noOverlap (w : PatchAddress) (writes : observedWrite s inst = some w) : a ≠ w := by
      apply noConflict
      simp only [observation, decoded, Option.bind_some, writes]
    rw [← exec_patch base s a b inst allowed noOverlap writable]
    exact .exec running ((fetch_patch _ _ _ _ stable).trans decoded)
  | halt_unmapped _ absent _ =>
    simp [observation, absent] at leaf
  | extern _ hooked _ _ =>
    have noHooks : (program base).externAt? s.pc = none := rfl
    rw [noHooks] at hooked
    contradiction
  | extern_fault _ hooked _ =>
    have noHooks : (program base).externAt? s.pc = none := rfl
    rw [noHooks] at hooked
    contradiction

/-- A single stable, disjoint peer byte write can move from any boundary of
the traced execution to the other side without changing local observations.
The theorem compares live instruction fetches in both executions. -/
theorem retires_patch {base : PatchAddress} {s t : State} {n : Nat} {trace : List Observation}
    (run : Retires (program base) n trace s t) (a : PatchAddress) (b : BitVec 8)
    (leaf : ∀ e ∈ trace, e.leaf = true ∧ e.granted = true)
    (code : ∀ e ∈ trace, ∀ j, j < 4 → e.fetch + BitVec.ofNat 64 j ≠ a)
    (output : ∀ e ∈ trace, ∀ w, e.write = some w → a ≠ w) :
    Retires (program base) n trace (patchState s a b) (patchState t a b) := by
  induction run with
  | refl => exact .refl _
  | step transition tail ih =>
    have inside := leaf _ List.mem_cons_self
    have stable := code _ List.mem_cons_self
    have conflict := output _ List.mem_cons_self
    have next := step_patch (b := b) transition inside.1 inside.2 stable conflict
    have rest := ih (fun e h => leaf e (List.mem_cons_of_mem _ h))
      (fun e h => code e (List.mem_cons_of_mem _ h))
      (fun e h => output e (List.mem_cons_of_mem _ h))
    have replay := Retires.step next rest
    rw [observation_patch _ _ _ _ stable] at replay
    exact replay

end Discv5.StoreBE.ARM64
