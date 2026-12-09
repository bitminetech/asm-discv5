import Proofs.Discv5ShellClockARM64WindowsPrefix
import Proofs.Discv5ShellClockARM64WindowsImport

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem region_cells_after_child {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) {region : Region}
    (frameApart : region.Disjoint (frame s)) (childApart : region.Disjoint (childFrame s)) :
    ∀ a, region.Contains a → t.mem.cells a = s.mem.cells a := by
  intro a inRegion
  have away : ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 64 a := by
    rintro ⟨i, hi, eq⟩
    have inside : (childFrame s).Contains a := by
      rw [eq]
      exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
    exact childApart a inRegion inside
  have awayFrame : ¬ (frame s).Contains a := frameApart a inRegion
  rw [(child_frame entry clock done).1 a away, child_memory]
  exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) awayFrame

theorem region_cells_after_store {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) t) {region : Region}
    (frameApart : region.Disjoint (frame s)) (childApart : region.Disjoint (childFrame s))
    (tickApart : region.Disjoint (tick s)) :
    ∀ a, region.Contains a → (storedTime s t).mem.cells a = s.mem.cells a := by
  intro a inRegion
  have ptr : (positiveBranch s t).readReg64 (.gpr 19) = destination s := (child_saved_registers abi).2.1
  have apart : ¬ Discv5.ShellSockaddr.ARM64.Within (destination s) 8 a := by
    rintro ⟨i, hi, eq⟩
    have inTick : (tick s).Contains a := by
      rw [eq]
      apply Discv5.Bucket.ARM64.offset_in entry.tickValid
      change i < 40
      omega
    exact tickApart a inRegion inTick
  change ((positiveBranch s t).mem.write64 ((positiveBranch s t).readReg64 (.gpr 19)) _).cells a = _
  rw [ptr, Discv5.Bucket.ARM64.write64_outside _ _ _ _ apart]
  exact region_cells_after_child entry clock done frameApart childApart a inRegion

theorem import_after_store {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) t) :
    Loaded importWords (importPC s.pc) (storedTime s t).mem := by
  have same := region_cells_after_store entry clock done abi
    (entry.stable (frame s) (by simp)).2.2.1
    (entry.stable (childFrame s) (by simp)).2.2.1
    (entry.stable (tick s) (by simp)).2.2.1
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.rngThunk i
  have bytes (j : Nat) (hj : j < 4) :
      (storedTime s t).mem.cells (Discv5.ShellNow.ARM64.System.sitePC (importPC s.pc) i.val + BitVec.ofNat 64 j) =
        s.mem.cells (Discv5.ShellNow.ARM64.System.sitePC (importPC s.pc) i.val + BitVec.ofNat 64 j) := by
    apply same
    have fit : 4 * i.val + j < (importCode s).size := by
      change 4 * i.val + j < 12
      have length : importWords.length = 3 := by decide +kernel
      have bounded : i.val < 3 := by simpa only [length] using i.isLt
      omega
    have inside := Discv5.Bucket.ARM64.offset_in entry.importValid fit
    simpa only [importCode, Discv5.ShellNow.ARM64.System.sitePC, BitVec.ofNat_add, BitVec.add_assoc] using inside
  exact ⟨align, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ bytes).trans exec,
    (Discv5.ENREndpoint.ARM64.read32_same _ bytes).trans encoded⟩

theorem slot_after_store {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) t) :
    (storedTime s t).mem.canRead (slot s.pc) 8 = true ∧ (storedTime s t).mem.read64 (slot s.pc) = rngAPI := by
  have same := region_cells_after_store entry clock done abi
    (entry.stable (frame s) (by simp)).2.2.2.1
    (entry.stable (childFrame s) (by simp)).2.2.2.1
    (entry.stable (tick s) (by simp)).2.2.2.1
  have bytes : ∀ j < 8, (storedTime s t).mem.cells (slot s.pc + BitVec.ofNat 64 j) =
      s.mem.cells (slot s.pc + BitVec.ofNat 64 j) := by
    intro j hj
    apply same
    exact Discv5.Bucket.ARM64.offset_in entry.slotValid hj
  exact ⟨(Discv5.ENREndpoint.ARM64.canRead_same _ _ bytes).trans entry.rngSlotRead,
    (Discv5.ENREndpoint.ARM64.read64_same _ bytes).trans entry.rngAddress⟩

end Discv5.ShellClock.ARM64.Windows
