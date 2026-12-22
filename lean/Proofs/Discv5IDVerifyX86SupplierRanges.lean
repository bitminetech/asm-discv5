import Proofs.Discv5IDVerifyX86SupplierFamily

namespace Discv5.IDVerify.Supplier.X86_64

open X86
open Crypto.Keccak256 (decodeSequence byteLength instructionAt fetchBytes)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def routineOffset (r : Routine) := ((fullFamily 0).address r).toNat

theorem image_address (base : Val) (r : Routine) :
    (fullFamily base).address r = base + BitVec.ofNat 64 (routineOffset r) := by
  simpa [routineOffset] using (full_fits base r).1

theorem image_fits (base : Val) (r : Routine) :
    routineOffset r + byteLength ((fullFamily base).bytes r) ≤ 6088 := by
  rw [(full_fits base r).2.1]
  exact (full_fits base r).2.2

private def routines : List Routine :=
  [.main (), .lift .parent, .lift .power, .lift (.field .mul), .lift (.field .add), .lift (.field .sub),
    .product .main, .product (.add .parent), .product (.double .parent),
    .product (.add (.field .mul)), .product (.add (.field .add)), .product (.add (.field .sub)),
    .product (.double (.field .mul)), .product (.double (.field .add)), .product (.double (.field .sub)),
    .affine .parent, .affine (.leaf .power), .affine (.leaf .multiply)]

private theorem listed (r : Routine) : r ∈ routines := by
  cases r <;> rename_i i <;> cases i
  all_goals try (rename_i j; cases j)
  all_goals try (rename_i op; cases op)
  all_goals simp [routines]

def representative : Nat → Routine
  | 0 => .main ()
  | 1136 => .lift .parent
  | 1728 => .product .main
  | 2240 => .product (.add .parent)
  | 3648 => .product (.double .parent)
  | 4464 => .affine .parent
  | 4624 => .lift .power
  | 4896 => .lift (.field .mul)
  | 5872 => .lift (.field .add)
  | _ => .lift (.field .sub)

open private decoded from Proofs.X86_64.FieldReplay

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
theorem representative_image (r : Routine) (off : Nat) :
    let whole := fullFamily 0#64
    let canonical := representative (routineOffset r)
    Crypto.X86_64.FieldReplay.decodeAt (whole.decoder canonical) (whole.bytes canonical) off =
      Crypto.X86_64.FieldReplay.decodeAt (whole.decoder r) (whole.bytes r) off := by
  simp only [Crypto.X86_64.FieldReplay.decodeAt]
  apply congrArg (fun table => instructionAt table off)
  cases r <;> rename_i i <;> cases i
  all_goals try (rename_i j; cases j)
  all_goals try (rename_i op; cases op)
  all_goals rfl

def span (r : Routine) : Nat × Nat :=
  (routineOffset r, routineOffset r + byteLength ((fullFamily 0#64).bytes r))

private theorem disjoint_or_combined :
    let spans := routines.map span
    spans.all (fun a => spans.all (fun b => decide (a.1 = b.1 ∨ a.2 ≤ b.1 ∨ b.2 ≤ a.1))) = true := by
  decide +kernel

theorem spans_separate (r q : Routine) :
    routineOffset r = routineOffset q ∨ (span r).2 ≤ routineOffset q ∨ (span q).2 ≤ routineOffset r := by
  have left := List.mem_map_of_mem (f := span) (listed r)
  have right := List.mem_map_of_mem (f := span) (listed q)
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint_or_combined _ left) _ right)

theorem decoder_fixed (base : Val) (r : Routine) :
    (fullFamily base).decoder r = (fullFamily 0#64).decoder r := by
  cases r <;> rfl

theorem image_fixed (base : Val) (r : Routine) :
    (fullFamily base).bytes r = (fullFamily 0#64).bytes r := (full_fits base r).2.1

end Discv5.IDVerify.Supplier.X86_64
