import ImportedProofs.Secp256k1PublicKey.Coordinates
import ImportedProofs.Secp256k1PointMul.X86_64.Callable
import ImportedProofs.Secp256k1PointAffine.X86_64.Coordinates

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86 (Cpu Val Mem)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointMul.X86_64 (Invocation CallableResult destination source pointAt scalarAt ValueAt)
open Secp256k1PointAffine.X86_64 (outputPair xValue yValue zValue)

theorem valueAt_limbs (m : Mem) (p : Val) : ValueAt m p = (readLimbs m p).value := by
  simp only [Secp256k1PointMul.X86_64.ValueAt, Secp256k1PointDouble.X86_64.ValueAt,
    Crypto.P256.ModAdd.X86_64.readLimbs, readLimbs, Crypto.X86_64.byteView_read64]

theorem child_arithmetic {base : Val} {inv : Invocation base} {mulOut affineIn affineOut : Cpu}
    (scalar : scalarAt inv.cpu = d) (valid : validScalar d)
    (point : pointAt inv.cpu.mem (source inv.cpu).base = generator)
    (computed : CallableResult inv mulOut)
    (input : affineIn.regs.get .rsi = (destination inv.cpu).base)
    (linkedValues : ∀ off : Val, off = 0 ∨ off = 32 ∨ off = 64 →
      ValueAt affineIn.mem ((destination inv.cpu).base + off) =
      ValueAt mulOut.mem ((destination inv.cpu).base + off))
    (affineResult : outputPair affineIn affineOut.mem =
      Secp256k1PointAffine.affine (xValue affineIn) (yValue affineIn) (zValue affineIn)) :
    Matches d (.valid (encodeCoordinates (outputPair affineIn affineOut.mem).1
      (outputPair affineIn affineOut.mem).2)) := by
  rw [affineResult]
  unfold xValue yValue zValue Secp256k1PointAffine.X86_64.callInput
  rw [input]
  let p := (destination inv.cpu).base
  have same (off : Val) (fit : off = 0 ∨ off = 32 ∨ off = 64) :
      (readLimbs affineIn.mem (p + off)).value = (readLimbs mulOut.mem (p + off)).value :=
    by simpa only [valueAt_limbs] using linkedValues off fit
  have x : (readLimbs affineIn.mem p).value = (readLimbs mulOut.mem p).value := by
    have eq := same 0 (.inl rfl)
    change (readLimbs affineIn.mem (p + 0#64)).value = (readLimbs mulOut.mem (p + 0#64)).value at eq
    simpa only [BitVec.add_zero] using eq
  rw [x, same 32#64 (.inr (.inl rfl)), same 64#64 (.inr (.inr rfl))]
  simp only [← valueAt_limbs]
  apply affine_matches valid
  have result := computed.scalarMul
  rw [point, scalar] at result
  exact ⟨computed.output, result⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64
