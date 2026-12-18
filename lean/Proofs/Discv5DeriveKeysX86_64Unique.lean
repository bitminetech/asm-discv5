import Proofs.Discv5DeriveKeysX86_64EndPublic

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Keccak256 (byteLength instructionAt fetchBytes)
open Crypto.X86_64.FieldReplay (fetch loaded fetch_loaded)

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def routines : List Image :=
  [.wrapper, .lift .lift, .lift .power, .lift .multiply, .lift .add, .lift .subtract,
   .mul .wrapper,
   .mul (.add .wrapper), .mul (.add (.child .mul)),
   .mul (.add (.child .add)), .mul (.add (.child .sub)),
   .mul (.double .wrapper), .mul (.double (.child .mul)),
   .mul (.double (.child .add)), .mul (.double (.child .sub)),
   .affine .wrapper, .affine .exponentiate, .affine .multiply]

private theorem listed (i : Image) : i ∈ routines := by
  cases i with
  | wrapper => simp [routines]
  | mul j =>
    cases j with
    | wrapper => simp [routines]
    | add j | double j =>
      cases j with
      | wrapper => simp [routines]
      | child op => cases op <;> simp [routines]
  | affine j => cases j <;> simp [routines]
  | lift j => cases j <;> simp [routines]

private def routineOffset (i : Image) := (routine 0 i).base.toNat

private def representative : Nat → Image
  | 0 => .wrapper
  | 3792 => .lift .lift
  | 4384 => .mul .wrapper
  | 4896 => .mul (.add .wrapper)
  | 6336 => .mul (.double .wrapper)
  | 7168 => .affine .wrapper
  | 7344 => .lift .power
  | 7568 => .lift .multiply
  | 8528 => .lift .add
  | _ => .lift .subtract

open private decoded from Proofs.X86_64.FieldReplay

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
private theorem representative_image (r : Image) (off : Nat) :
    let whole := familyAt 0#64
    let canonical := representative (routineOffset r)
    Crypto.X86_64.FieldReplay.decodeAt (whole.decoder canonical) (whole.bytes canonical) off =
      Crypto.X86_64.FieldReplay.decodeAt (whole.decoder r) (whole.bytes r) off := by
  simp only [Crypto.X86_64.FieldReplay.decodeAt]
  apply congrArg (fun table => instructionAt table off)

  cases r with
  | wrapper => rfl
  | mul j =>
    cases j with
    | wrapper => rfl
    | add j | double j =>
      cases j with
      | wrapper => rfl
      | child op => cases op with
        | mul => rfl
        | add | sub => decide +kernel
  | affine j => cases j <;> rfl
  | lift j => cases j <;> rfl

private def span (r : Image) : Nat × Nat :=
  (routineOffset r, routineOffset r + byteLength ((familyAt 0#64).bytes r))

private theorem disjoint_or_combined :
    let spans := routines.map span
    spans.all (fun a => spans.all (fun b => decide (a.1 = b.1 ∨ a.2 ≤ b.1 ∨ b.2 ≤ a.1))) = true := by
  decide +kernel

private theorem spans_separate (r q : Image) :
    routineOffset r = routineOffset q ∨ (span r).2 ≤ routineOffset q ∨ (span q).2 ≤ routineOffset r := by
  have left := List.mem_map_of_mem (f := span) (listed r)
  have right := List.mem_map_of_mem (f := span) (listed q)
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint_or_combined _ left) _ right)

private theorem decoder_fixed (base : Val) (i : Image) :
    (familyAt base).decoder i = (familyAt 0#64).decoder i := by
  cases i with
  | wrapper => rfl
  | mul j =>
    cases j with
    | wrapper => rfl
    | add j | double j =>
      cases j with
      | wrapper => rfl
      | child op => cases op <;> rfl
  | affine j => cases j <;> rfl
  | lift j => cases j <;> rfl

private theorem image_fixed (base : Val) (i : Image) :
    (familyAt base).bytes i = (familyAt 0#64).bytes i := by
  cases i with
  | wrapper => rfl
  | mul j =>
    cases j with
    | wrapper => rfl
    | add j | double j =>
      cases j with
      | wrapper => rfl
      | child op => cases op <;> rfl
  | affine j => cases j <;> rfl
  | lift j => cases j <;> rfl

private theorem observed_field {op : Instr} (s : Cpu)
    (h : Crypto.P256.ModAdd.X86_64.LocalForm op) :
    Crypto.P256.ModAdd.X86_64.dataAccesses s op = Crypto.Kzg.FrMul.X86_64.dataAccesses s op := by
  cases h with
  | scalar scalar =>
    obtain ⟨kind, eq⟩ := scalar
    unfold Crypto.Kzg.FrMul.X86_64.dataAccesses
    rw [eq]
    cases kind <;> rfl
  | select _ _ _ _ _ eq | selectRegister _ _ _ _ eq => subst op; rfl

private theorem canonical_observations (base : Val) (i : Image) (s : Cpu) (op : Instr)
    (form : (familyAt base).form i op) :
    (familyAt base).observes i s op =
      (familyAt 0).observes (representative (routineOffset i)) s op := by
  cases i with
  | wrapper => rfl
  | mul j =>
    cases j with
    | wrapper => rfl
    | add j | double j =>
      cases j with
      | wrapper => rfl
      | child op => cases op with
        | mul => rfl
        | add | sub => exact observed_field s form
  | affine j => cases j <;> rfl
  | lift j => cases j <;> rfl

open private relocate from ImportedProofs.Secp256k1ECDH.X86_64.Geometry

private theorem image_address (base : Val) (r : Image) :
    (familyAt base).address r = base + BitVec.ofNat 64 (routineOffset r) := by
  rw [routineOffset, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact relocate base r

open private nonempty_images from ImportedProofs.Secp256k1ECDH.X86_64.FirstReturn
open Crypto.Keccak256 (decodedBytes)

theorem decode_inside {decode : Array UInt8 → Option Instr}
    {bytes : List (Array UInt8)} {off : Nat} {expected : Instr}
    (pos : bytes.all (fun chunk => decide (0 < chunk.size)) = true)
    (loc : Crypto.X86_64.FieldReplay.decodeAt decode bytes off = some expected) :
    off < byteLength bytes := by
  unfold Crypto.X86_64.FieldReplay.decodeAt instructionAt at loc
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, expected) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  obtain ⟨range⟩ := decodedBytes scanned present
  have chunk : range.bytes ∈ bytes := (congrArg (range.bytes ∈ ·) range.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have positive := of_decide_eq_true (List.all_eq_true.mp pos range.bytes chunk)
  have length := congrArg byteLength range.partition
  have bound : off < byteLength (bytes) := by
    rw [range.address]
    simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
    omega
  exact bound

private theorem checked_fetch {base : Val} {r : Image} {s : Cpu} {i : Instr}
    (known : loaded ((familyAt base).bytes r) ((familyAt base).address r) s)
    (actual : fetch ((familyAt base).decoder r) ((familyAt base).bytes r) ((familyAt base).address r) s = some i) :
    ∃ off : Nat, (s.rip - base).toNat = routineOffset r + off ∧
      off < byteLength ((familyAt 0#64).bytes r) ∧
      Crypto.X86_64.FieldReplay.decodeAt ((familyAt 0#64).decoder r) ((familyAt 0#64).bytes r) off = some i := by
  let start := (familyAt base).address r
  let off := (s.rip - start).toNat
  have atFetch := actual
  change (do
    let expected ← Crypto.X86_64.FieldReplay.decodeAt ((familyAt base).decoder r) ((familyAt base).bytes r) off
    (familyAt base).decoder r (fetchBytes (fun address => UInt8.ofBitVec (s.mem.read address)) s.rip expected.len)) =
      some i at atFetch
  obtain ⟨expected, atSite, _⟩ := Option.bind_eq_some_iff.mp atFetch
  have parsed := atSite
  rw [decoder_fixed, image_fixed] at parsed
  have fits := decode_inside (nonempty_images 0#64 r) parsed
  have extent : routineOffset r + byteLength ((familyAt 0#64).bytes r) ≤ 0x23b8 := bounds r
  have capacity : off < 2^64 := by omega
  have address : s.rip = start + BitVec.ofNat 64 off :=
    (Crypto.ARM64.Imported.address_reconstruct start s.rip).symm
  have decoded := fetch_loaded known address capacity atSite
  have step : expected = i := Option.some.inj (decoded.symm.trans actual)
  subst expected
  refine ⟨off, ?_, fits, parsed⟩
  rw [address, show start = base + _ from image_address base r, BitVec.add_assoc, ← BitVec.ofNat_add,
    Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem key_fetch_unique {base : Val} {r q : Image} {s : Cpu} {i j : Instr}
    (known : loaded ((familyAt base).bytes r) ((familyAt base).address r) s)
    (otherKnown : loaded ((familyAt base).bytes q) ((familyAt base).address q) s)
    (form : (familyAt base).form r i) (otherForm : (familyAt base).form q j)
    (left : fetch ((familyAt base).decoder r) ((familyAt base).bytes r) ((familyAt base).address r) s = some i)
    (right : fetch ((familyAt base).decoder q) ((familyAt base).bytes q) ((familyAt base).address q) s = some j) :
    i = j ∧ (familyAt base).observes r s i = (familyAt base).observes q s j := by
  obtain ⟨off, loc, fits, decoded⟩ := checked_fetch known left
  obtain ⟨other, position, within, parsed⟩ := checked_fetch otherKnown right
  rcases spans_separate r q with same | before | after
  · have equal : off = other := by omega
    have image := representative_image r off
    have otherImage := representative_image q other
    rw [← image, same, equal, otherImage] at decoded
    cases Option.some.inj (decoded.symm.trans parsed)
    refine ⟨rfl, ?_⟩
    rw [canonical_observations _ _ _ _ form, canonical_observations _ _ _ _ otherForm, same]
  · unfold span at before
    dsimp only at before
    omega
  · unfold span at after
    dsimp only at after
    omega

end Discv5.Imported.Secp256k1ECDH.X86_64
