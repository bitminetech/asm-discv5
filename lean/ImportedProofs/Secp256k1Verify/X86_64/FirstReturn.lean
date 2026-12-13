import ImportedProofs.Secp256k1Verify.X86_64.Admission
import ImportedProofs.Secp256k1Verify.X86_64.FlagReplay
import ImportedProofs.Secp256k1PointMul.X86_64.ChildImage
import ImportedProofs.Secp256k1LiftX.X86_64.FirstReturn

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Keccak256 (byteLength fetchBytes decodeSequence)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Secp256k1LiftX.X86_64 (returnPC)

private theorem decode_bound {decode : Array UInt8 → Option Instr} {start : Nat}
    {bytes : List (Array UInt8)} {i : Instr} (decoded : Crypto.X86_64.FieldReplay.decodeAt decode bytes start = some i) :
    start < byteLength bytes := by
  change (do
    let row ← (← Crypto.Keccak256.decodeSequence decode Instr.len (byteLength bytes) 0 bytes).find?
      (fun entry => entry.1 == start)
    pure row.2) = some i at decoded
  obtain ⟨rows, scanned, lookup⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨row, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : row = (start, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  have fit : ∀ (limit p : Nat) (chunks : List (Array UInt8)) (sites : List (Nat × Instr)),
      Crypto.Keccak256.decodeSequence decode Instr.len limit p chunks = some sites →
      (p ≤ limit ∧ ∀ row ∈ sites, row.1 < limit) := by
    intro limit p chunks
    induction chunks generalizing p with
    | nil =>
      intro sites done
      by_cases eq : p = limit
      · simp [Crypto.Keccak256.decodeSequence, eq] at done
        subst sites
        simp [eq]
      · simp [Crypto.Keccak256.decodeSequence, eq] at done
    | cons head tail ih =>
      intro sites done
      cases code : decode head with
      | none => simp [Crypto.Keccak256.decodeSequence, code] at done
      | some op =>
        by_cases positive : 0 < op.len ∧ op.len = head.size
        · have sizePos : 0 < head.size := positive.2 ▸ positive.1
          cases deeper : Crypto.Keccak256.decodeSequence decode Instr.len limit (p + head.size) tail with
          | none => simp [Crypto.Keccak256.decodeSequence, code, positive, sizePos, guard, deeper] at done
          | some after =>
            have rows : (p, op) :: after = sites := by
              simpa [Crypto.Keccak256.decodeSequence, code, positive, sizePos, guard, deeper] using done
            subst sites
            obtain ⟨extent, others⟩ := ih _ _ deeper
            refine ⟨by omega, ?_⟩
            intro r mem
            rcases List.mem_cons.mp mem with rfl | earlier
            · exact Nat.lt_of_lt_of_le (by omega : p < p + head.size) extent
            · exact others r earlier
        · simp [Crypto.Keccak256.decodeSequence, code, guard, positive] at done
  exact (fit _ _ _ _ scanned).2 _ present


def routineOffset (r : FullRoutine) : Nat := ((fullFamily 0).address r).toNat

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem image_address (base : Val) (r : FullRoutine) :
    (fullFamily base).address r = base + BitVec.ofNat 64 (routineOffset r) := by
  cases r with
  | flags => exact (BitVec.add_zero _).symm
  | basic r =>
    cases r with
    | verify => exact (BitVec.add_zero _).symm
    | lift part =>
      change part.address (base + BitVec.ofNat 64 liftOffset) = _
      unfold Secp256k1LiftX.X86_64.Routine.address
      rw [BitVec.add_assoc]
      cases part <;> rfl
    | scalar part =>
      change Secp256k1PointMul.X86_64.imageAddress (base + BitVec.ofNat 64 pointMulOffset) part = _
      rw [Secp256k1PointMul.X86_64.image_address_at, BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold routineOffset
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      apply congrArg (fun x => base + x)
      change _ = Secp256k1PointMul.X86_64.imageAddress (0#64 + BitVec.ofNat 64 pointMulOffset) part
      rw [Secp256k1PointMul.X86_64.image_address_at, BitVec.zero_add, ← BitVec.ofNat_add]
    | add part =>
      cases part with
      | wrapper => rfl
      | child op =>
        change base + BitVec.ofNat 64 pointAddOffset + _ = _
        rw [BitVec.add_assoc]
        cases op <;> rfl
    | affine part =>
      cases part <;> change _ = base + _ <;> try rfl
      all_goals
        simp only [fullFamily, family, affineOffset, Secp256k1PointAffine.X86_64.familyAt,
          Secp256k1PointAffine.X86_64.powBase, Crypto.P256.ModPow.X86_64.familyAt, BitVec.add_assoc]
        rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem image_fits (base : Val) (r : FullRoutine) :
    routineOffset r + byteLength ((fullFamily base).bytes r) ≤ 0x1998 := by
  change routineOffset r + byteLength ((fullFamily 0).bytes r) ≤ 0x1998
  cases r with
  | flags => decide +kernel
  | basic r =>
    cases r with
    | verify => decide +kernel
    | lift part => cases part <;> decide +kernel
    | affine part => cases part <;> decide +kernel
    | add part => cases part with
      | wrapper => decide +kernel
      | child op => cases op <;> decide +kernel
    | scalar part => cases part with
      | wrapper => decide +kernel
      | add i => cases i with
        | wrapper => decide +kernel
        | child op => cases op <;> decide +kernel
      | double i => cases i with
        | wrapper => decide +kernel
        | child op => cases op <;> decide +kernel

theorem Entry.code_within {s : Cpu} {a : Authority} (h : Entry s a) (r : FullRoutine) (i : Nat)
    (fits : i < byteLength ((fullFamily s.rip).bytes r)) :
    (scope s).protected ((fullFamily s.rip).address r + BitVec.ofNat 64 i) := by
  have image := image_fits s.rip r
  rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inl (.inr (.inr (.inr (.inl (caller_region_contains_offset (linked s) h.image.extent
    (routineOffset r + i) (by change _ < 0x1998; omega))))))

theorem Entry.fetch_inside {s t : Cpu} {a : Authority} {r : FullRoutine} {op : Instr} (h : Entry s a)
    (fetched : fetch ((fullFamily s.rip).decoder r) ((fullFamily s.rip).bytes r) ((fullFamily s.rip).address r) t = some op) :
    (linked s).Contains t.rip := by
  let base := (fullFamily s.rip).address r
  let off := (t.rip - base).toNat
  change (do
    let expected ← Crypto.X86_64.FieldReplay.decodeAt ((fullFamily s.rip).decoder r) ((fullFamily s.rip).bytes r) off
    (fullFamily s.rip).decoder r (fetchBytes (fun address => UInt8.ofBitVec (t.mem.read address)) t.rip expected.len)) =
      some op at fetched
  obtain ⟨_, atSite, _⟩ := Option.bind_eq_some_iff.mp fetched
  have fits := decode_bound atSite
  have extent := image_fits s.rip r
  have address : t.rip = base + BitVec.ofNat 64 off := by
    unfold off
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  rw [address, show base = _ from image_address s.rip r, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ h.image.extent _ (by change _ < 0x1998; omega)

theorem Entry.before_return {s t out : Cpu} {a b : Authority} {trace : List Event} (h : Entry s a)
    (replay : LinkedReplay (fullFamily s.rip) b t trace out) :
    ∀ event ∈ trace, event.1 ≠ returnPC s := by
  induction replay with
  | nil => simp
  | @step before after r op tail data live fetched form events grants rest ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | earlier
    · intro atReturn
      exact h.outsideLink (atReturn ▸ h.fetch_inside fetched)
    · exact ih e earlier

end Discv5.Imported.Secp256k1Verify.X86_64
