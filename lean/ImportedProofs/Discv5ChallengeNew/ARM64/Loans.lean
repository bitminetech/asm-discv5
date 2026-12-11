import ImportedProofs.Discv5ChallengeNew.ARM64.Memory
import Proofs.ARM64.ImportedWholeCall

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 12000

def ownCode (s : State) : Region := ⟨s.pc, 252⟩
def copyCode (s : State) : Region := ⟨copyBase s.pc, 48⟩

theorem shared_code {s : State} {sha : Word} {region : Region} {p : Word}
    (member : region ∈ codeRegions s sha) (inside : region.Contains p) :
    (scope s sha).shared p :=
  ⟨region, by simp [member], inside⟩

theorem shared_data {s : State} {sha : Word} {region : Region} {p : Word}
    (member : region ∈ dataRegions s) (inside : region.Contains p) :
    (scope s sha).shared p :=
  ⟨region, by simp [member], inside⟩

theorem Frame.allPerm {s : State} {m : Memory} (frame : Frame s m)
    (predicate : Option Perm → Bool) (address : Word) (length : Nat) :
    m.allPerm predicate address length = s.mem.allPerm predicate address length := by
  induction length generalizing address with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, frame.perm, ih]

theorem Frame.exec {s : State} {m : Memory} (frame : Frame s m) (p : Word) (n : Nat) :
    m.canExec p n = s.mem.canExec p n :=
  frame.allPerm _ p n

theorem Frame.write {s : State} {m : Memory} (frame : Frame s m) (p : Word) (n : Nat) :
    m.canWrite p n = s.mem.canWrite p n :=
  frame.allPerm _ p n

theorem Frame.read_slice {s : State} {m : Memory} {sha calls} (frame : Frame s m)
    (entry : Entry s sha calls) {r : Region} (loan : r ∈ dataRegions s)
    (offset n : Nat) (bound : offset + n ≤ r.bytes) :
    m.canRead (r.base + BitVec.ofNat 64 offset) n = true := by
  apply caller_region_read m r (entry.readValid r loan) _ offset n bound
  intro p inside
  have before := entry.reads p ⟨r, by simp [loan], inside⟩
  rw [canRead_cells_eq m s.mem p 1]
  · exact before
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using frame.keepsShared entry (shared_data loan inside)

theorem Frame.write_slice {s : State} {m : Memory} {sha calls} (frame : Frame s m)
    (entry : Entry s sha calls) {r : Region} (valid : r.Valid)
    (loan : ∀ p, r.Contains p → (scope s sha).exclusive p)
    (offset n : Nat) (bound : offset + n ≤ r.bytes) :
    m.canWrite (r.base + BitVec.ofNat 64 offset) n = true := by
  rw [frame.write]
  exact caller_region_write s.mem r valid (fun p hp => entry.writes p (loan p hp)) offset n bound

theorem frame_keeps_wrapper {s : State} {m : Memory} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s m) : (program s.pc).CodeLoaded m := by
  apply codeLoaded_of_cells entry.wrapper
  intro i hi
  have valid := entry.codeValid (ownCode s) (by simp [codeRegions, ownCode])
  have hit : (ownCode s).Contains (site s.pc i) :=
    caller_region_contains_offset _ valid i (by simpa [program, Program.ofWords, Image.arm64] using hi)
  exact frame.keepsShared entry (shared_code (by simp [codeRegions, ownCode]) hit)

theorem Frame.copyLoaded {s : State} {m : Memory} {sha calls} (frame : Frame s m)
    (entry : Entry s sha calls) : Copy.ARM64.ImageLoaded (copyBase s.pc) m := by
  intro i
  obtain ⟨aligned, executable, loaded⟩ := entry.copy i
  refine ⟨aligned, (frame.exec _ _).trans executable, ?_⟩
  apply Eq.trans _ loaded
  apply read32_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have valid := entry.codeValid (copyCode s) (by simp [codeRegions, copyCode])
  have hit := caller_region_contains_offset (copyCode s) valid (4 * i.val + j.val)
    (by change 4 * i.val + j.val < 48; have := i.isLt; have := j.isLt; omega)
  exact frame.keepsShared entry (shared_code (by simp [codeRegions, copyCode]) hit)

theorem slot_in_written {s : State} {sha calls} (entry : Entry s sha calls)
    {offset n : Nat} (bound : offset + n ≤ 135) {p : Word}
    (inside : (regionSlice (slotLoan s) offset n).Contains p) : Written s p := by
  have contained := regionSlice_inside (slotLoan s) offset n entry.slotValid (by
    change offset + n ≤ 136
    omega) p inside
  refine ⟨writtenSlot s, by simp, ?_⟩
  change (challenge s).toNat ≤ p.toNat ∧ p.toNat < (challenge s).toNat + 135
  change (challenge s).toNat ≤ p.toNat ∧ p.toNat < (challenge s).toNat + 136 at contained
  have offFit : (challenge s).toNat + offset < 2^64 := by
    have fit := entry.slotValid
    change (challenge s).toNat + 136 ≤ 2^64 at fit
    omega
  change (challenge s + BitVec.ofNat 64 offset).toNat ≤ p.toNat ∧
    p.toNat < (challenge s + BitVec.ofNat 64 offset).toNat + n at inside
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
    Nat.mod_eq_of_lt offFit] at inside
  omega

theorem return_grant {s : State} {m : Memory} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s m) (off : Nat) (align : off % 4 = 0) (fit : off + 4 ≤ 252) :
    (site s.pc off).toNat % 4 = 0 ∧ m.canExec (site s.pc off) 4 = true := by
  have image := codeLoaded_iff.mp (frame_keeps_wrapper entry frame)
  have size : (program s.pc).code.length = 252 := by
    change (Image.arm64.flatMap Program.wordToBytesLE).length = 252
    decide +kernel
  have large : s.pc.toNat + 252 ≤ 2^64 :=
    entry.codeValid (ownCode s) (by simp [codeRegions, ownCode])
  have noWrap : s.pc.toNat + off < 2^64 := by omega
  refine ⟨?_, ?_⟩
  · have base : s.pc.toNat % 4 = 0 := image.1
    unfold site
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt noWrap, Nat.add_mod, base, align]
  · unfold Memory.canExec
    apply (allPerm_true_iff m (·.x) _ _).mpr
    intro i hi
    have bytes := image.2.2 (off + i) (by rw [size]; omega)
    rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
    change (m.perm (s.pc + BitVec.ofNat 64 (off + i))).x = true
    have perms := bytes.2.1
    change m.perm (s.pc + BitVec.ofNat 64 (off + i)) = some Perm.rx at perms
    rw [perms]
    rfl

theorem return_outside_copy {s : State} {sha calls} (entry : Entry s sha calls)
    (off : Nat) (fit : off < 252) :
    ¬(copyCode s).Contains (site s.pc off) := by
  have valid := entry.codeValid (ownCode s) (by simp [codeRegions, ownCode])
  have hit := caller_region_contains_offset (ownCode s) valid off fit
  have separation := entry.codeSeparate
  unfold codeRegions at separation
  intro inside
  exact (List.pairwise_cons.mp separation).1 (copyCode s) (by simp [copyCode]) _ ⟨hit, inside⟩

end Discv5.ChallengeNew.ARM64
