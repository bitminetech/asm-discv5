import ImportedProofs.Secp256k1PointMul.ARM64.Geometry

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem image_bytes (base : Word) (i : Image) :
    (images base i).code.length = (codeRegion base i).bytes := by
  cases i with
  | wrapper => change (images 0 .wrapper).code.length = 364; decide +kernel
  | add i => exact Secp256k1PointAdd.ARM64.image_bytes _ i
  | double i => exact Secp256k1PointDouble.ARM64.image_bytes _ i

theorem image_base (base : Word) (i : Image) :
    (images base i).base = (codeRegion base i).base := by
  cases i with
  | wrapper => rfl
  | add i => exact Secp256k1PointAdd.ARM64.image_base _ i
  | double i => exact Secp256k1PointDouble.ARM64.image_base _ i

theorem fetch_inside {base pc : Word} {i : Image} {ins : Arm64.Instr}
    (valid : (codeRegion base i).Valid) (fetched : (images base i).fetch pc = some ins) :
    (codeRegion base i).Contains pc := by
  let off := (pc - (images base i).base).toNat
  have inside : off < (images base i).code.length := by
    by_contra outside
    have dropped : (images base i).code.drop off = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    unfold Arm64.Program.fetch Arm64.Program.readWordOff at fetched
    change (if ((images base i).externAt? pc).isSome then none else
      (if off % 4 ≠ 0 then none else match (images base i).code.drop off with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode) = some ins at fetched
    rw [dropped] at fetched
    split at fetched
    · contradiction
    · split at fetched <;> contradiction
  rw [image_bytes] at inside
  have restore : (codeRegion base i).base + BitVec.ofNat 64 off = pc := by
    rw [← image_base]
    change (images base i).base + BitVec.ofNat 64 (pc - (images base i).base).toNat = pc
    rw [BitVec.ofNat_toNat]
    bv_omega
  rw [← restore]
  exact caller_region_contains_offset _ valid off inside

theorem trace_before_return {base continuation : Word} {s t : Arm64.State}
    {obs : List InstructionObservation} (run : LinkedExecution (images base) s obs t)
    (valid : ∀ i, (codeRegion base i).Valid)
    (outside : ∀ i, ¬ (codeRegion base i).Contains continuation) :
    ∀ e ∈ obs, e.pc ≠ continuation := by
  induction run with
  | nil => simp
  | @step before _ _ i _ _ _ site _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | tail
    · intro hit
      change before.pc = continuation at hit
      exact outside i (hit ▸ fetch_inside (valid i) site)
    · exact ih _ tail

end Discv5.Imported.Secp256k1PointMul.ARM64
