import Proofs.Discv5DeriveKeysX86_64SupplierPair

namespace Crypto.Secp256k1.ECDH.X86_64.Discv5Peer
open X86
open Crypto.Keccak256 (byteLength instructionAt fetchBytes decodedBytes)
open Crypto.X86_64.FieldReplay (fetch loaded fetch_loaded)

set_option maxRecDepth 40000
set_option maxHeartbeats 9000000

private def routines : List Image :=
  [.main, .lift .parent, .lift .power, .lift (.field .mul), .lift (.field .add), .lift (.field .sub),
   .multiply .main,
   .multiply (.add .parent), .multiply (.add (.field .mul)),
   .multiply (.add (.field .add)), .multiply (.add (.field .sub)),
   .multiply (.double .parent), .multiply (.double (.field .mul)),
   .multiply (.double (.field .add)), .multiply (.double (.field .sub)),
   .affine .parent, .affine (.leaf .power), .affine (.leaf .multiply)]

private theorem listed (i : Image) : i ∈ routines := by
  rcases i with _ | (_ | (_ | _ | _) | _) |
    (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals simp [routines]

def routineOffset (i : Image) := ((family 0).address i).toNat

private def representative : Nat → Image
  | 0 => .main
  | 3792 => .lift .parent
  | 4384 => .multiply .main
  | 4896 => .multiply (.add .parent)
  | 6304 => .multiply (.double .parent)
  | 7120 => .affine .parent
  | 7280 => .lift .power
  | 7552 => .lift (.field .mul)
  | 8528 => .lift (.field .add)
  | _ => .lift (.field .sub)

private theorem representative_image (r : Image) (off : Nat) :
    let whole := family 0#64
    let canonical := representative (routineOffset r)
    Crypto.X86_64.FieldReplay.decodeAt (whole.decoder canonical) (whole.bytes canonical) off =
      Crypto.X86_64.FieldReplay.decodeAt (whole.decoder r) (whole.bytes r) off := by
  rcases r with _ | (_ | (_ | _ | _) | _) |
    (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals rfl

private def span (r : Image) : Nat × Nat :=
  (routineOffset r, routineOffset r + byteLength ((family 0#64).bytes r))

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
    (family base).decoder i = (family 0#64).decoder i := by
  rcases i with _ | (_ | (_ | _ | _) | _) |
    (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals rfl

theorem image_fixed (base : Val) (i : Image) :
    (family base).bytes i = (family 0#64).bytes i := by
  rcases i with _ | (_ | (_ | _ | _) | _) |
    (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals rfl

private theorem canonical_observations (base : Val) (i : Image) (s : Cpu) (op : Instr) :
    (family base).observes i s op = (family 0).observes (representative (routineOffset i)) s op := by
  rcases i with _ | (_ | (_ | _ | _) | _) |
    (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals rfl

theorem image_address (base : Val) (r : Image) :
    (family base).address r = base + BitVec.ofNat 64 (routineOffset r) := by
  have shift (n : Val) : base + n = base + ((0 : Val) + n) :=
    congrArg (base + ·) (BitVec.zero_add n).symm
  rw [routineOffset, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rcases r with _ | (_ | (_ | _ | _) | _) |
    (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals
    simp only [family, liftBase, mulBase, affineBase,
      LiftX.X86_64.family, LiftX.X86_64.Image.address, LiftX.X86_64.fieldBase, LiftX.X86_64.powerBase,
      PointMul.X86_64.family, PointMul.X86_64.addBase, PointMul.X86_64.doubleBase,
      PointDouble.X86_64.family, PointDouble.X86_64.Image.address, PointAdd.X86_64.family,
      PointAdd.X86_64.Image.address, PointAffine.X86_64.family, PointAffine.X86_64.Image.address,
      PointAffine.X86_64.childFamily, PointAffine.X86_64.powerBase, ModPow.X86_64.familyAt,
      BitVec.add_assoc]
  all_goals first | exact shift _ | exact (BitVec.add_zero base).symm

theorem nonempty_images (im : Image) :
    ((family 0#64).bytes im).all (fun chunk => decide (0 < chunk.size)) = true := by
  rcases im with _ | (_ | (_ | _ | _) | _) |
    (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals decide +kernel

theorem bounds (r : Image) : routineOffset r + byteLength ((family 0#64).bytes r) ≤ 0x2228 := by
  rcases r with _ | (_ | (_ | _ | _) | _) |
    (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals decide +kernel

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

theorem checked_fetch {base : Val} {r : Image} {s : Cpu} {i : Instr}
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
  have fits := decode_inside (nonempty_images r) parsed
  have extent : routineOffset r + byteLength ((family 0#64).bytes r) ≤ 0x2228 := bounds r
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
    (known : loaded ((family base).bytes r) ((family base).address r) s)
    (otherKnown : loaded ((family base).bytes q) ((family base).address q) s)
    (left : fetch ((family base).decoder r) ((family base).bytes r) ((family base).address r) s = some i)
    (right : fetch ((family base).decoder q) ((family base).bytes q) ((family base).address q) s = some j) :
    i = j ∧ (family base).observes r s i = (family base).observes q s j := by
  obtain ⟨off, loc, fits, decoded⟩ := checked_fetch known left
  obtain ⟨other, position, within, parsed⟩ := checked_fetch otherKnown right
  rcases spans_separate r q with same | before | after
  · have equal : off = other := by omega
    have image := representative_image r off
    have otherImage := representative_image q other
    rw [← image, same, equal, otherImage] at decoded
    cases Option.some.inj (decoded.symm.trans parsed)
    refine ⟨rfl, ?_⟩
    rw [canonical_observations base r s i, canonical_observations base q s i, same]
  · unfold span at before
    dsimp only at before
    omega
  · unfold span at after
    dsimp only at after
    omega

end Crypto.Secp256k1.ECDH.X86_64.Discv5Peer
