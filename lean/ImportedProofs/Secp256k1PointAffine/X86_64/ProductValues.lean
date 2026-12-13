import ImportedProofs.Secp256k1PointAffine.X86_64.ProductGeometry
import ImportedProofs.Secp256k1PointAffine.X86_64.PowerLocals

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.P256.ModMul.X86_64 (InputValues readLimbs initialLeft initialRight initialInverse initialModulus)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement read_word_of_agreement)

def ProductSite.output (site : ProductSite) (s : Cpu) : Region :=
  regionSlice (callOutput s) site.coordinateOffset 32

def ProductSite.left (site : ProductSite) (s : Cpu) : Region :=
  regionSlice (if site.isDecode then callOutput s else callInput s) site.coordinateOffset 32

def ProductSite.right (site : ProductSite) (s : Cpu) : Region :=
  regionSlice (callStack s) site.rightOffset 32

structure ProductValues (site : ProductSite) (t c : Cpu) (s : Cpu) : Prop where
  left : initialLeft c = (readLimbs t.mem (site.left s).base).value
  right : initialRight c = (readLimbs t.mem (site.right s).base).value
  modulus : initialModulus c = (readLimbs t.mem (fieldRecord s).base).value
  inverse : initialInverse c = (t.mem.readSize .q ((fieldRecord s).base + 32#64)).toNat

attribute [local irreducible] ProductSite.callee

theorem ProductCalled.values {s t : Cpu} {a : Authority} {site : ProductSite}
    (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t)
    (h : WrapperEntry s a) : ProductValues site t (site.callee t) s := by
  have frame := (h.product_apart called ctx).1
  have scratchInside : ∀ p, (productScratch s).Contains p → (callStack s).Contains p :=
    regionSlice_inside _ 128 56 h.stackRead.extent (by change 184 ≤ 304; decide)
  have leftFull : (if site.isDecode then callOutput s else callInput s).Valid := by
    cases site <;> first | exact h.input.extent | exact h.outputRead.extent
  have leftFits : site.coordinateOffset + 32 ≤ (if site.isDecode then callOutput s else callInput s).bytes := by
    cases site <;> first | change 32 ≤ 96; decide | change 32 ≤ 64; decide |
      change 64 ≤ 96; decide | change 64 ≤ 64; decide
  have leftValid : (site.left s).Valid := regionSlice_valid _ _ _ leftFull leftFits
  have leftApart (p : Val) (inside : (site.left s).Contains p) :
      ¬ (Crypto.P256.ModMul.X86_64.stackRegion (site.callee t)).Contains p := by
    rw [called.stack_region ctx]
    intro scratch
    have full := regionSlice_inside _ _ _ leftFull leftFits p inside
    have owned := scratchInside p scratch
    cases site <;>
      first | exact h.stackPoint p ⟨owned, full⟩ | exact h.stackOutput p ⟨owned, full⟩
  have rightFits : site.rightOffset + 32 ≤ (callStack s).bytes := by
    change site.rightOffset + 32 ≤ 304
    cases site <;> decide
  have rightValid : (site.right s).Valid := regionSlice_valid _ _ _ h.stackRead.extent rightFits
  have rightApart (p : Val) (inside : (site.right s).Contains p) :
      ¬ (Crypto.P256.ModMul.X86_64.stackRegion (site.callee t)).Contains p := by
    rw [called.stack_region ctx]
    exact fun scratch => regionSlices_disjoint _ 128 56 _ 32 h.stackRead.extent
      (by cases site <;> decide) rightFits p ⟨scratch, inside⟩
  have fieldApart (p : Val) (inside : (fieldRecord s).Contains p) :
      ¬ (Crypto.P256.ModMul.X86_64.stackRegion (site.callee t)).Contains p := by
    rw [called.stack_region ctx]
    intro scratch
    exact h.stackCode p ⟨scratchInside p scratch,
      regionSlice_inside _ modulusOffset 72 h.imageValid (by change 0x670 ≤ 0x798; decide) p inside⟩
  have kept (p : Val) (apart : ¬(Crypto.P256.ModMul.X86_64.stackRegion (site.callee t)).Contains p) :
      (pushedMemory (site.callee t) 6).read p = t.mem.read p := by
    have gap : 48 ≤ (p - savedBase (site.callee t)).toNat :=
      (by decide : 48 ≤ 56).trans (caller_outside_delta _ frame p apart)
    exact (Crypto.P256.ModMul.X86_64.pushed_byte _ p gap).trans (called.kept frame p apart)
  have leftSame := read_limbs_of_agreement t.mem (pushedMemory (site.callee t) 6) (site.left s) leftValid
    (by change 32 ≤ 32; decide) (fun p hit => kept p (leftApart p hit))
  have rightSame := read_limbs_of_agreement t.mem (pushedMemory (site.callee t) 6) (site.right s) rightValid
    (by change 32 ≤ 32; decide) (fun p hit => kept p (rightApart p hit))
  have fieldSame := read_limbs_of_agreement t.mem (pushedMemory (site.callee t) 6) (fieldRecord s) h.field.extent
    (by change 32 ≤ 72; decide) (fun p hit => kept p (fieldApart p hit))
  have inverseSame := read_word_of_agreement t.mem (pushedMemory (site.callee t) 6) (fieldRecord s) h.field.extent
    (fun p hit => kept p (fieldApart p hit)) 32 (by change 40 ≤ 72; decide)
  have leftBase := congrArg Region.base (called.left_region ctx)
  have rightBase := congrArg Region.base (called.right_region ctx)
  have tableBase := congrArg Region.base (called.table_region ctx)
  change (site.callee t).regs.get .rsi = (site.left s).base at leftBase
  change (site.callee t).regs.get .rdx = (site.right s).base at rightBase
  change (site.callee t).regs.get .rcx = (fieldRecord s).base + 0#64 at tableBase
  rw [BitVec.add_zero] at tableBase
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold initialLeft
    rw [leftBase, leftSame]
  · unfold initialRight
    rw [rightBase, rightSame]
  · unfold initialModulus
    rw [tableBase, fieldSame]
  · unfold initialInverse
    rw [tableBase, inverseSame]

end Discv5.Imported.Secp256k1PointAffine.X86_64
