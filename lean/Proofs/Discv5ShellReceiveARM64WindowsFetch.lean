import Requirements.Discv5ShellReceiveARM64WindowsEntry
import Proofs.Discv5BucketARM64Frame
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe)

set_option maxRecDepth 4096

theorem fetch_loaded {base start : Address} {m : Memory} {text : List (BitVec 32)}
    (loaded : Loaded text start m) (slot : Fin text.length) :
    (program base).fetchMem m (sitePC start slot.val) = decode text[slot.val] := by
  obtain ⟨aligned, execute, word⟩ := loaded slot
  have noExternal : (program base).externAt? (sitePC start slot.val) = none := rfl
  change (sitePC start slot.val).toNat % 4 = 0 at aligned
  change m.canExec (sitePC start slot.val) 4 = true at execute
  change m.read32 (sitePC start slot.val) = _ at word
  simp only [Program.fetchMem, noExternal, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, execute, Bool.not_true, word]

/-- Writes by the receiver are limited to its stack loan and event. -/
def Frame (owner s : State) : Prop :=
  (∀ a, (∀ region ∈ ownerWrites owner, ¬region.Contains a) → s.mem.cells a = owner.mem.cells a) ∧
    (∀ a, s.mem.perm a = owner.mem.perm a) ∧
    ∀ a n, owner.mem.canRead a n = true → s.mem.canRead a n = true

theorem stable_loaded {api table socket deadline owner s} (entry : Entry api table socket deadline owner)
    (frame : Frame owner s) {text : List (BitVec 32)} {base : Address}
    (linked : ⟨base, text.length * 4⟩ ∈ linkedCode owner)
    (loaded : Loaded text base owner.mem) :
    Loaded text base s.mem := by
  intro slot
  obtain ⟨align, execute, word⟩ := loaded slot
  let region : Region := ⟨base, text.length * 4⟩
  have valid := entry.regionsValid region (by simp [region, linked])
  have same (j : Nat) (fits : j < 4) :
      s.mem.cells (sitePC base slot.val + BitVec.ofNat 64 j) =
        owner.mem.cells (sitePC base slot.val + BitVec.ofNat 64 j) := by
    apply frame.1
    intro result written
    exact entry.immutable region (by simp [region, linked]) result written _
      (by
        rw [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact Discv5.Bucket.ARM64.offset_in valid (by
          change 4 * slot.val + j < text.length * 4
          have := slot.isLt
          omega))
  exact ⟨align, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same).trans execute,
    (Discv5.ENREndpoint.ARM64.read32_same _ same).trans word⟩

theorem retire_wrapper {api table socket deadline owner s} (entry : Entry api table socket deadline owner)
    (loaded : Loaded words owner.pc s.mem) (slot : Slot) {instr : Instr} {error : Option UInt32}
    (running : s.status = .Running) (pc : s.pc = pcAt owner.pc slot)
    (decoded : decode words[slot.val] = some instr) (loan : AccessLoan owner s instr) :
    Replay api owner socket s error [.nativeInstruction (observe instr s)] []
      ((program owner.pc).evalInst instr s) error := by
  let region : Region := ⟨owner.pc, body.length⟩
  have code : region ∈ codeRegions owner.pc := by simp [region, codeRegions]
  have linked : region ∈ linkedCode owner := by simp [linkedCode, code]
  have valid := entry.regionsValid region (by simp [linked])
  have inside : region.Contains s.pc := by
    rw [pc]
    exact Discv5.Bucket.ARM64.offset_in valid (by
      change 4 * slot.val < body.length
      have fit := slot.isLt
      change slot.val < 79 at fit
      change 4 * slot.val < 316
      omega)
  have notReturn : s.pc ≠ resume owner := fun same =>
    entry.resumeOutside region linked (same ▸ inside)
  have fetched : (program owner.pc).fetchMem s.mem s.pc = some instr := by
    rw [pc]
    simpa only [pcAt, sitePC] using (fetch_loaded (base := owner.pc) loaded slot).trans decoded
  exact .instruction instr running notReturn ⟨region, code, inside⟩ fetched
    ⟨owner.pc, words, by simp, slot, pc, decoded⟩ loan (.done _ _)

end Discv5.ShellReceive.ARM64.Windows
