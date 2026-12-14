import Proofs.Discv5IDVerifyX86PublicInputs

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Keccak256 (decodeSequence byteLength instructionAt fetchBytes)
open Crypto.X86_64.FieldReplay (fetch loaded fetch_loaded)
open Discv5.Imported.Secp256k1Verify.X86_64 (FullRoutine Routine fullFamily routineOffset image_address)

private def routines : List FullRoutine :=
  [.flags, .basic .verify,
   .basic (.lift .lift), .basic (.lift .power), .basic (.lift .multiply), .basic (.lift .add), .basic (.lift .subtract),
   .basic (.scalar .wrapper),
   .basic (.scalar (.add .wrapper)), .basic (.scalar (.add (.child .mul))),
   .basic (.scalar (.add (.child .add))), .basic (.scalar (.add (.child .sub))),
   .basic (.scalar (.double .wrapper)), .basic (.scalar (.double (.child .mul))),
   .basic (.scalar (.double (.child .add))), .basic (.scalar (.double (.child .sub))),
   .basic (.add .wrapper), .basic (.add (.child .mul)), .basic (.add (.child .add)), .basic (.add (.child .sub)),
   .basic (.affine .wrapper), .basic (.affine .exponentiate), .basic (.affine .multiply)]

private theorem listed (r : FullRoutine) : r ∈ routines := by
  cases r with
  | flags => simp [routines]
  | basic r =>
    cases r with
    | verify => simp [routines]
    | lift p => cases p <;> simp [routines]
    | affine p => cases p <;> simp [routines]
    | add p => cases p with
      | wrapper => simp [routines]
      | child op => cases op <;> simp [routines]
    | scalar p => cases p with
      | wrapper => simp [routines]
      | add i => cases i with
        | wrapper => simp [routines]
        | child op => cases op <;> simp [routines]
      | double i => cases i with
        | wrapper => simp [routines]
        | child op => cases op <;> simp [routines]

private def representative : Nat → FullRoutine
  | 0 => .flags
  | 1136 => .basic (.lift .lift)
  | 1728 => .basic (.scalar .wrapper)
  | 2240 => .basic (.add .wrapper)
  | 3680 => .basic (.scalar (.double .wrapper))
  | 4512 => .basic (.affine .wrapper)
  | 4688 => .basic (.lift .power)
  | 4912 => .basic (.lift .multiply)
  | 5872 => .basic (.lift .add)
  | _ => .basic (.lift .subtract)

open private decoded from Proofs.X86_64.FieldReplay

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
private theorem representative_image (r : FullRoutine) (off : Nat) :
    let whole := fullFamily 0#64
    let canonical := representative (routineOffset r)
    Crypto.X86_64.FieldReplay.decodeAt (whole.decoder canonical) (whole.bytes canonical) off =
      Crypto.X86_64.FieldReplay.decodeAt (whole.decoder r) (whole.bytes r) off := by
  simp only [Crypto.X86_64.FieldReplay.decodeAt]
  apply congrArg (fun table => instructionAt table off)
  cases r with
  | flags => rfl
  | basic r =>
    cases r with
    | verify => rfl
    | lift p => cases p <;> rfl
    | affine p => cases p <;> rfl
    | add p => cases p with
      | wrapper => rfl
      | child op => cases op with
        | mul => rfl
        | add | sub => decide +kernel
    | scalar p => cases p with
      | wrapper => rfl
      | add i => cases i with
        | wrapper => rfl
        | child op => cases op with
          | mul => rfl
          | add | sub => decide +kernel
      | double i => cases i with
        | wrapper => rfl
        | child op => cases op with
          | mul => rfl
          | add | sub => decide +kernel

private def span (r : FullRoutine) : Nat × Nat :=
  (routineOffset r, routineOffset r + byteLength ((fullFamily 0#64).bytes r))

private theorem disjoint_or_combined :
    let spans := routines.map span
    spans.all (fun a => spans.all (fun b => decide (a.1 = b.1 ∨ a.2 ≤ b.1 ∨ b.2 ≤ a.1))) = true := by
  decide +kernel

private theorem spans_separate (r q : FullRoutine) :
    routineOffset r = routineOffset q ∨ (span r).2 ≤ routineOffset q ∨ (span q).2 ≤ routineOffset r := by
  have left := List.mem_map_of_mem (f := span) (listed r)
  have right := List.mem_map_of_mem (f := span) (listed q)
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint_or_combined _ left) _ right)

private theorem decoder_fixed (base : Val) (r : FullRoutine) :
    (fullFamily base).decoder r = (fullFamily 0#64).decoder r := by
  cases r with
  | flags => rfl
  | basic r =>
    cases r with
    | verify => rfl
    | lift p => cases p <;> rfl
    | affine p => cases p <;> rfl
    | add p => cases p <;> rfl
    | scalar p => cases p <;> rfl

private theorem image_fixed (base : Val) (r : FullRoutine) :
    (fullFamily base).bytes r = (fullFamily 0#64).bytes r := by
  cases r with
  | flags => rfl
  | basic r =>
    cases r with
    | verify => rfl
    | lift p => cases p <;> rfl
    | affine p => cases p <;> rfl
    | add p => cases p <;> rfl
    | scalar p => cases p <;> rfl

open private decode_bound from ImportedProofs.Secp256k1Verify.X86_64.FirstReturn

private theorem checked_fetch {base : Val} {r : FullRoutine} {s : Cpu} {i : Instr}
    (known : loaded ((fullFamily base).bytes r) ((fullFamily base).address r) s)
    (actual : fetch ((fullFamily base).decoder r) ((fullFamily base).bytes r) ((fullFamily base).address r) s = some i) :
    ∃ off : Nat, (s.rip - base).toNat = routineOffset r + off ∧
      off < byteLength ((fullFamily 0#64).bytes r) ∧
      Crypto.X86_64.FieldReplay.decodeAt ((fullFamily 0#64).decoder r) ((fullFamily 0#64).bytes r) off = some i := by
  let start := (fullFamily base).address r
  let off := (s.rip - start).toNat
  have atFetch := actual
  change (do
    let expected ← Crypto.X86_64.FieldReplay.decodeAt ((fullFamily base).decoder r) ((fullFamily base).bytes r) off
    (fullFamily base).decoder r (fetchBytes (fun address => UInt8.ofBitVec (s.mem.read address)) s.rip expected.len)) =
      some i at atFetch
  obtain ⟨expected, atSite, _⟩ := Option.bind_eq_some_iff.mp atFetch
  have parsed := atSite
  rw [decoder_fixed, image_fixed] at parsed
  have fits := decode_bound parsed
  have extent := Discv5.Imported.Secp256k1Verify.X86_64.image_fits 0#64 r
  have capacity : off < 2^64 := by omega
  have address : s.rip = start + BitVec.ofNat 64 off :=
    (Crypto.ARM64.Imported.address_reconstruct start s.rip).symm
  have decoded := fetch_loaded known address capacity atSite
  have step : expected = i := Option.some.inj (decoded.symm.trans actual)
  subst expected
  refine ⟨off, ?_, fits, parsed⟩
  rw [address, show start = base + _ from image_address base r, BitVec.add_assoc, ← BitVec.ofNat_add,
    Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem verifier_fetch_unique {base : Val} {r q : FullRoutine} {s : Cpu} {i j : Instr}
    (images : ∀ image, loaded ((fullFamily base).bytes image) ((fullFamily base).address image) s)
    (left : fetch ((fullFamily base).decoder r) ((fullFamily base).bytes r) ((fullFamily base).address r) s = some i)
    (right : fetch ((fullFamily base).decoder q) ((fullFamily base).bytes q) ((fullFamily base).address q) s = some j) :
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

end Discv5.IDVerify.X86_64
