import Proofs.Discv5IPLANARM64Run
import Requirements.Discv5IPLANARM64

namespace Discv5.IPLAN.ARM64
open Arm64
open Discv5.Copy.ARM64 (writeBytes_readable)

def OutsideRead (a : Addr) (event : Observation) : Prop :=
  ∀ p w, event.read = some (p, w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ a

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

private theorem patch_readable (m : Memory) (a p : Addr) (b : BitVec 8) (width : Nat)
    (apart : ∀ i < width, p + BitVec.ofNat 64 i ≠ a) :
    (m.write8 a b).canRead p width = m.canRead p width := by
  change (m.writeBytes a [b]).canRead p width = _
  apply writeBytes_readable
  rintro q ⟨i, hi, rfl⟩ ⟨j, hj, equal⟩
  have zero : j = 0 := by simp at hj; omega
  subst j
  exact apart i hi (by simpa using equal)

private theorem patch_read8 (m : Memory) (a p : Addr) (b : BitVec 8) (apart : p ≠ a) :
    (m.write8 a b).read8 p = m.read8 p := by
  simp [Memory.read8, Memory.write8, apart]

private theorem patch_read64 (m : Memory) (a p : Addr) (b : BitVec 8)
    (apart : ∀ i < 8, p + BitVec.ofNat 64 i ≠ a) :
    (m.write8 a b).read64 p = m.read64 p := by
  simp only [Memory.read64]
  have h (i : Nat) (hi : i < 8) := patch_read8 m a (p + BitVec.ofNat 64 i) b (apart i hi)
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem load64_patch (base : Addr) (s : State) (p : Addr) (b : BitVec 8)
    (dst src : BitVec 5) (off : Addr)
    (grant : ReadGranted s (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)))
    (outside : OutsideRead p (observe s (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)))) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) (patch s p b) =
      patch ((program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s) p b := by
  let ptr := s.readReg64 (.gpr src) + off
  have read : s.mem.canRead ptr 8 = true := grant ptr 8 rfl
  have apart : ∀ i < 8, ptr + BitVec.ofNat 64 i ≠ p := outside ptr 8 rfl
  have newGrant : (patch s p b).mem.canRead ((patch s p b).readReg64 (.gpr src) + off) 8 = true :=
    (patch_readable s.mem p ptr b 8 apart).trans read
  rw [ldr64_effect base _ dst src off newGrant, ldr64_effect base s dst src off read]
  change (((patch s p b).writeReg64 (.gpr dst) ((s.mem.write8 p b).read64 ptr)).advancePC) = _
  rw [patch_read64 s.mem p ptr b apart]
  rfl

private theorem load8_patch (base : Addr) (s : State) (p : Addr) (b : BitVec 8)
    (dst src : BitVec 5) (off : Addr)
    (grant : ReadGranted s (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)))
    (outside : OutsideRead p (observe s (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)))) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)) (patch s p b) =
      patch ((program base).evalInst (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)) s) p b := by
  let ptr := s.readReg64 (.gpr src) + off
  have read : s.mem.canRead ptr 1 = true := grant ptr 1 rfl
  have apart : ∀ i < 1, ptr + BitVec.ofNat 64 i ≠ p := outside ptr 1 rfl
  have newGrant : (patch s p b).mem.canRead ((patch s p b).readReg64 (.gpr src) + off) 1 = true :=
    (patch_readable s.mem p ptr b 1 apart).trans read
  rw [ldr8_effect base _ dst src off newGrant, ldr8_effect base s dst src off read]
  change (((patch s p b).writeReg64 (.gpr dst) (((s.mem.write8 p b).read8 ptr).zeroExtend 64)).advancePC) = _
  rw [patch_read8 s.mem p ptr b (by simpa using apart 0 (by decide))]
  rfl

set_option maxHeartbeats 1700000 in
set_option linter.unusedSimpArgs false in
private theorem leaf_patch (base : Addr) (s : State) (p : Addr) (b : BitVec 8) (i : Instr)
    (member : i ∈ instructions) (grant : ReadGranted s i) (outside : OutsideRead p (observe s i)) :
    (program base).evalInst i (patch s p b) = patch ((program base).evalInst i s) p b := by
  have flags : (patch s p b).pstate = s.pstate := rfl
  have reg (w : Arm64.Width) (r : Reg) : (patch s p b).readReg w r = s.readReg w r := rfl
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact load64_patch _ _ _ _ _ _ _ grant outside
    | exact load8_patch _ _ _ _ _ _ _ grant outside
    | rfl
    | (change
        (if ((s.readReg .W64 .x3 == 0#64) != true) then (patch s p b).setPC ((patch s p b).pc + 44#64)
          else (patch s p b).advancePC) =
        patch (if ((s.readReg .W64 .x3 == 0#64) != true) then s.setPC (s.pc + 44#64) else s.advancePC) p b;
       split <;> rfl)
    | (simp only [Program.evalInst, execInstWithSvc, flags, reg]; split <;> rfl)

theorem replay_patch {base stop a : Addr} {s t : State} {trace : List Observation} (b : BitVec 8)
    (run : Replay base stop s trace t)
    (allowed : ∀ event ∈ trace, event.instruction ∈ instructions)
    (fetches : ∀ event ∈ trace, ∀ j < 4, event.pc + BitVec.ofNat 64 j ≠ a)
    (reads : ∀ event ∈ trace, OutsideRead a event)
    (granted : ∀ event ∈ trace, ∀ address width, event.read = some (address, width) →
      s.mem.canRead address width = true) :
    Replay base stop (patch s a b) trace (patch t a b) := by
  induction run with
  | done => exact .done _
  | @next s t i trail running first fetched _ ih =>
    have member : i ∈ instructions := allowed (observe s i) List.mem_cons_self
    have fetchSeparate (j : Nat) (hj : j < 4) : s.pc + BitVec.ofNat 64 j ≠ a :=
      fetches (observe s i) List.mem_cons_self j hj
    have fetchedPatched := (fetch_patch base s a b fetchSeparate).trans fetched
    have readGrant := granted (observe s i) List.mem_cons_self
    have memory := congrArg State.mem (leaf_frame base s i member readGrant)
    have tail := ih (fun e h => allowed e (List.mem_cons_of_mem _ h))
      (fun e h => fetches e (List.mem_cons_of_mem _ h)) (fun e h => reads e (List.mem_cons_of_mem _ h))
      (fun e h x w p => memory.symm ▸ granted e (List.mem_cons_of_mem _ h) x w p)
    rw [← leaf_patch base s a b i member readGrant (reads _ List.mem_cons_self)] at tail
    have step := Replay.next (s := patch s a b) running first fetchedPatched tail
    simpa only [observed_patch] using step

end Discv5.IPLAN.ARM64
