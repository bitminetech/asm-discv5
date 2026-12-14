import ImportedProofs.Secp256k1Decompress.X86_64.FirstReturn

namespace Discv5.ENRDecode.X86_64.PointDecode

open X86
open Crypto.Keccak256 (byteLength fetchBytes)
open Crypto.X86_64.FieldReplay (fetch loaded fetch_loaded)
open Discv5.Imported.Secp256k1Decompress.X86_64 (Routine family routineOffset image_address)

private def routines : List Routine :=
  [.decompress, .lift .lift, .lift .power, .lift .multiply, .lift .add, .lift .subtract,
   .affine .wrapper, .affine .exponentiate, .affine .multiply]

private theorem listed (r : Routine) : r ∈ routines := by
  cases r with
  | decompress => simp [routines]
  | lift part => cases part <;> simp [routines]
  | affine part => cases part <;> simp [routines]


private def representative : Nat → Routine
  | 0 => .decompress
  | 0xfb0 => .lift .lift
  | 0x1ce0 => .affine .wrapper
  | 0x1d90 => .lift .power
  | 0x1e70 => .lift .multiply
  | 0x2230 => .lift .add
  | _ => .lift .subtract

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem representative_image (r : Routine) (off : Nat) :
    let whole := family 0#64
    let canonical := representative (routineOffset r)
    Crypto.X86_64.FieldReplay.decodeAt (whole.decoder canonical) (whole.bytes canonical) off =
      Crypto.X86_64.FieldReplay.decodeAt (whole.decoder r) (whole.bytes r) off := by
  cases r with
  | decompress => rfl
  | lift part => cases part <;> rfl
  | affine part => cases part <;> rfl

private def span (r : Routine) : Nat × Nat :=
  (routineOffset r, routineOffset r + byteLength ((family 0#64).bytes r))

private theorem disjoint_or_combined :
    let spans := routines.map span
    spans.all (fun a => spans.all (fun b => decide (a.1 = b.1 ∨ a.2 ≤ b.1 ∨ b.2 ≤ a.1))) = true := by
  decide +kernel

private theorem spans_separate (r q : Routine) :
    routineOffset r = routineOffset q ∨ (span r).2 ≤ routineOffset q ∨ (span q).2 ≤ routineOffset r := by
  have left := List.mem_map_of_mem (f := span) (listed r)
  have right := List.mem_map_of_mem (f := span) (listed q)
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint_or_combined _ left) _ right)


private theorem decoder_fixed (base : Val) (r : Routine) :
    (family base).decoder r = (family 0#64).decoder r := by
  cases r with
  | decompress => rfl
  | lift part => cases part <;> rfl
  | affine part => cases part <;> rfl

private theorem image_fixed (base : Val) (r : Routine) :
    (family base).bytes r = (family 0#64).bytes r := by
  cases r with
  | decompress => rfl
  | lift part => cases part <;> rfl
  | affine part => cases part <;> rfl

open private decode_bound from ImportedProofs.Secp256k1Decompress.X86_64.FirstReturn

private theorem checked_fetch {base : Val} {r : Routine} {s : Cpu} {i : Instr}
    (known : loaded ((family base).bytes r) ((family base).address r) s)
    (actual : fetch ((family base).decoder r) ((family base).bytes r) ((family base).address r) s = some i) :
    ∃ off : Nat, (s.rip - base).toNat = routineOffset r + off ∧
      off < byteLength ((family 0#64).bytes r) ∧
      Crypto.X86_64.FieldReplay.decodeAt ((family 0#64).decoder r) ((family 0#64).bytes r) off = some i := by
  let start := (family base).address r
  let off := (s.rip - start).toNat
  have atFetch := actual
  change (do
    let expected ← Crypto.X86_64.FieldReplay.decodeAt ((family base).decoder r) ((family base).bytes r) off
    (family base).decoder r (fetchBytes (fun address => UInt8.ofBitVec (s.mem.read address)) s.rip expected.len)) =
      some i at atFetch
  obtain ⟨expected, atSite, _⟩ := Option.bind_eq_some_iff.mp atFetch
  have parsed := atSite
  rw [decoder_fixed, image_fixed] at parsed
  have fits := decode_bound parsed
  have extent := Discv5.Imported.Secp256k1Decompress.X86_64.image_fits 0#64 r
  have capacity : off < 2^64 := by omega
  have address : s.rip = start + BitVec.ofNat 64 off :=
    (Crypto.ARM64.Imported.address_reconstruct start s.rip).symm
  have decoded := fetch_loaded known address capacity atSite
  have step : expected = i := Option.some.inj (decoded.symm.trans actual)
  subst expected
  refine ⟨off, ?_, fits, parsed⟩
  rw [address, show start = base + _ from image_address base r, BitVec.add_assoc, ← BitVec.ofNat_add,
    Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem fetch_unique {base : Val} {r q : Routine} {s : Cpu} {i j : Instr}
    (images : ∀ image, loaded ((family base).bytes image) ((family base).address image) s)
    (left : fetch ((family base).decoder r) ((family base).bytes r) ((family base).address r) s = some i)
    (right : fetch ((family base).decoder q) ((family base).bytes q) ((family base).address q) s = some j) :
    i = j := by
  obtain ⟨off, loc, fits, decoded⟩ := checked_fetch (images r) left
  obtain ⟨other, position, within, parsed⟩ := checked_fetch (images q) right
  rcases spans_separate r q with same | before | after
  · have equal : off = other := by omega
    have image := representative_image r off
    have otherImage := representative_image q other
    rw [← image, same, equal, otherImage] at decoded
    exact Option.some.inj (decoded.symm.trans parsed)
  · unfold span at before
    dsimp only at before
    omega
  · unfold span at after
    dsimp only at after
    omega


end Discv5.ENRDecode.X86_64.PointDecode
