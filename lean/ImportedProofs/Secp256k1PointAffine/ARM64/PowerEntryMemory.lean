import ImportedProofs.Secp256k1PointAffine.ARM64.PowerGeometry

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite read64_eq_of_cells)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (assigned_reads)

private theorem entryState_run (s : Arm64.State) : entryState s = runDecoded entry s := rfl

attribute [local irreducible] entryState

private theorem branch_mem (s : Arm64.State) (delta : Word) :
    (Crypto.ChaCha20.ARM64.execute (.bl delta) s).mem = s.mem := rfl

theorem power_entry_memory (s : Arm64.State) : (powerEntry s).mem = (entryState s).mem :=
  branch_mem (entryState s) _

private theorem branch_status (s : Arm64.State) (delta : Word) :
    (Crypto.ChaCha20.ARM64.execute (.bl delta) s).status = s.status := rfl

theorem power_entry_status (s : Arm64.State) : (powerEntry s).status = (entryState s).status :=
  branch_status (entryState s) _

attribute [local irreducible] powerEntry

theorem WrapperEntry.power_jump {s : Arm64.State} (h : WrapperEntry s) :
    ∃ events, LinkedExecution (images s.pc) s events (powerEntry s) := by
  unfold powerEntry
  have entered := entry_effect s h.entryGrants
  have live : (runDecoded entry s).status = .Running := by
    rw [← entryState_run]
    exact entered.status.trans h.live
  have body := entry_replay rfl h.wrapper live
  have pc : (runDecoded entry s).pc = s.pc + 76#64 := by
    rw [← entryState_run]
    exact entered.pc
  have branch := exponentiate_replay pc (body.keeps_code h.wrapper) live
  have combined := body.append branch
  rw [← entryState_run] at combined
  exact ⟨_, combined⟩

theorem WrapperEntry.power_read {s : Arm64.State} (h : WrapperEntry s) (r : Region)
    (grant : Readable s.mem r) : Readable (powerEntry s).mem r := by
  refine ⟨grant.valid, ?_⟩
  intro p hit
  have before := grant.bytes p hit
  rw [power_entry_memory, (entry_effect s h.entryGrants).memory]
  unfold writeLimbs frameMem
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ before)

theorem WrapperEntry.power_write {s : Arm64.State} (h : WrapperEntry s) (r : Region)
    (grant : Writable s.mem r) : Writable (powerEntry s).mem r := by
  refine ⟨h.power_read r grant.toReadable, ?_⟩
  intro p hit
  rw [power_entry_memory, (entry_effect s h.entryGrants).memory]
  simpa only [writeLimbs, frameMem, writeWords_canWrite] using grant.writes p hit

theorem WrapperEntry.saveInside {s : Arm64.State} (h : WrapperEntry s) (p : Word)
    (hit : (saveRegion s).Contains p) : (callStack s).Contains p :=
  regionSlice_inside _ 224 96 h.stack.toReadable.valid (by change _ ≤ 320; decide) p (save_slice s ▸ hit)

theorem WrapperEntry.oneInside {s : Arm64.State} (h : WrapperEntry s) (p : Word)
    (hit : (oneRegion s).Contains p) : (callStack s).Contains p :=
  regionSlice_inside _ 192 32 h.stack.toReadable.valid (by change _ ≤ 320; decide) p (one_slice s ▸ hit)

theorem WrapperEntry.power_frame {s : Arm64.State} (h : WrapperEntry s) (p : Word)
    (away : ¬ (callStack s).Contains p) : (powerEntry s).mem.cells p = s.mem.cells p := by
  rw [power_entry_memory]
  have save : (saveRegion s).Valid := by
    rw [save_slice s]
    exact regionSlice_valid _ _ _ h.stack.toReadable.valid (by change _ ≤ 320; decide)
  have one : (oneRegion s).Valid := by
    rw [one_slice s]
    exact regionSlice_valid _ _ _ h.stack.toReadable.valid (by change _ ≤ 320; decide)
  exact entry_frame s h.entryGrants p save one (fun hit => away (h.saveInside p hit)) (fun hit => away (h.oneInside p hit))

theorem WrapperEntry.power_cells {s : Arm64.State} (h : WrapperEntry s) (r : Region) (off width : Nat)
    (valid : r.Valid) (away : (callStack s).Disjoint r) (fits : off + width ≤ r.bytes)
    (j : Nat) (inside : j < width) :
    (powerEntry s).mem.cells (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
      s.mem.cells (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have point := caller_region_contains_offset r valid (off + j) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at point
  exact h.power_frame _ (fun hit => away _ ⟨hit, point⟩)

theorem WrapperEntry.power_words {s : Arm64.State} (h : WrapperEntry s) (r : Region) (off : Nat)
    (valid : r.Valid) (away : (callStack s).Disjoint r) (fits : off + 32 ≤ r.bytes) :
    readLimbs (powerEntry s).mem (r.base + BitVec.ofNat 64 off) =
      readLimbs s.mem (r.base + BitVec.ofNat 64 off) := by
  apply readLimbs_octets_eq
  intro j inside
  exact read8_of_cell _ (h.power_cells r off 32 valid away fits j inside)

theorem WrapperEntry.power_word {s : Arm64.State} (h : WrapperEntry s) (r : Region) (off : Nat)
    (valid : r.Valid) (away : (callStack s).Disjoint r) (fits : off + 8 ≤ r.bytes) :
    (powerEntry s).mem.read64 (r.base + BitVec.ofNat 64 off) =
      s.mem.read64 (r.base + BitVec.ofNat 64 off) :=
  read64_eq_of_cells _ (fun j => h.power_cells r off 8 valid away fits j j.isLt)

end Discv5.Imported.Secp256k1PointAffine.ARM64
