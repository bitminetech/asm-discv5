import ImportedProofs.Secp256k1PointAffine.X86_64.ProductReplay

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.P256.ModMul.X86_64 (InputValues NativeResult initialLeft initialRight initialModulus
  readLimbs stackRegion resultRegion native_result_with_frame)
open Crypto.X86_64 (savedReg read64_write64)
open Crypto.P256.ModPow.X86_64 (bound_reference written_limbs written_outside write_one_outside)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

attribute [local irreducible] ProductSite.callee ProductSite.out

structure ProductReturned (site : ProductSite) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = site.continueAt base
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : (readLimbs t.mem (s.regs.get .rbx + site.coordinate)).value =
    Crypto.P256.ModMul.referenceValue (initialModulus (site.callee s))
      (initialLeft (site.callee s)) (initialRight (site.callee s))
  frame : ∀ p, ¬(stackRegion (site.callee s)).Contains p → ¬(resultRegion (site.callee s)).Contains p →
    t.mem.read p = s.mem.read p

private theorem safe_saved (i : Fin 6) :
    savedReg i ≠ .rsp ∧ savedReg i ≠ .rdi ∧ savedReg i ≠ .rsi ∧ savedReg i ≠ .rdx ∧ savedReg i ≠ .rcx := by
  have checked : ∀ j : Fin 6,
      savedReg j ≠ .rsp ∧ savedReg j ≠ .rdi ∧ savedReg j ≠ .rsi ∧ savedReg j ≠ .rdx ∧ savedReg j ≠ .rcx :=
    by decide +kernel
  exact checked i

theorem ProductCalled.return_word {site : ProductSite} {base : Val} {s : Cpu}
    (called : ProductCalled site base s (site.callee s)) :
    (site.callee s).mem.readSize .q ((site.callee s).regs.get .rsp) = site.continueAt base := by
  rw [called.stack, called.memory]
  exact read64_write64 _ _ _

private theorem link_slice (c : Cpu) :
    (⟨c.regs.get .rsp, 8⟩ : Region) = regionSlice (stackRegion c) 48 8 := by
  unfold regionSlice stackRegion savedBase
  congr 1
  exact (BitVec.sub_add_cancel _ _).symm

theorem ProductCalled.kept {site : ProductSite} {base : Val} {s : Cpu}
    (called : ProductCalled site base s (site.callee s))
    (valid : (stackRegion (site.callee s)).Valid)
    (p : Val) (apart : ¬(stackRegion (site.callee s)).Contains p) :
    (site.callee s).mem.read p = s.mem.read p := by
  let c := site.callee s
  let slot : Region := ⟨c.regs.get .rsp, 8⟩
  have slotValid : slot.Valid := by
    change (⟨c.regs.get .rsp, 8⟩ : Region).Valid
    rw [link_slice]
    exact regionSlice_valid _ _ _ valid (by change 56 ≤ 56; decide)
  have slotApart : ¬slot.Contains p := by
    change ¬(⟨c.regs.get .rsp, 8⟩ : Region).Contains p
    rw [link_slice]
    exact fun hit => apart (regionSlice_inside _ 48 8 valid (by change 56 ≤ 56; decide) p hit)
  have kept := write_one_outside s.mem slot slotValid (by change 8 ≤ 8; decide) (site.continueAt base) p slotApart
  change (s.mem.writeSize .q (c.regs.get .rsp) (site.continueAt base)).read p = _ at kept
  rw [called.stack] at kept
  rwa [called.memory]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in

theorem ProductSite.return_effect {base : Val} {s : Cpu} (site : ProductSite)
    (called : ProductCalled site base s (site.callee s))
    (inputs : InputValues (site.callee s))
    (frame : (stackRegion (site.callee s)).Valid) (destination : (resultRegion (site.callee s)).Valid)
    (apart : (stackRegion (site.callee s)).Disjoint (resultRegion (site.callee s)))
    (returnAddress : canonical (site.continueAt base) = true) :
    ProductReturned site base s (site.out s) := by
  let c := site.callee s
  have address : canonical (c.mem.readSize .q (c.regs.get .rsp)) = true := by
    rw [called.return_word]
    exact returnAddress
  obtain ⟨word, native⟩ := native_result_with_frame c inputs frame destination apart address
  have outEq : site.out s = Crypto.ChaCha20.X86_64.execute Crypto.P256.ModMul.X86_64.code c := by
    unfold ProductSite.out
    rfl
  rw [← outEq] at native
  refine ⟨native.returns.trans called.return_word, native.live, ?_, ?_, ?_, ?_⟩
  · rw [native.stack, called.stack, BitVec.sub_add_cancel]
  · intro i
    obtain ⟨sp, di, si, dx, cx⟩ := safe_saved i
    exact (native.saved i).trans (called.retained _ sp di si dx cx)
  · have mem := native.memory
    rw [called.destination] at mem
    rw [written_limbs _ _ mem]
    have mBound : initialModulus c < 256 ^ 32 := (readLimbs _ _).value_lt
    have lBound : initialLeft c < 256 ^ 32 := (readLimbs _ _).value_lt
    have rBound : initialRight c < 256 ^ 32 := (readLimbs _ _).value_lt
    have expectedBound : Crypto.P256.ModMul.referenceValue (initialModulus c) (initialLeft c)
        (initialRight c) < 256 ^ 32 :=
      (bound_reference _ _ _ inputs.modulus.positive).trans mBound
    have decoded := congrArg ofLE native.value
    change ofLE (toLE 32 word.value) =
      ofLE (Crypto.P256.ModMul.referenceBytes (toLE 32 (initialModulus c)) (toLE 32 (initialLeft c))
        (toLE 32 (initialRight c))) at decoded
    have wordBound : word.value < 256 ^ 32 := word.value_lt

    simpa only [Crypto.P256.ModMul.referenceBytes, ofLE_toLE, Nat.mod_eq_of_lt wordBound,
      Nat.mod_eq_of_lt mBound, Nat.mod_eq_of_lt lBound, Nat.mod_eq_of_lt rBound,
      Nat.mod_eq_of_lt expectedBound] using decoded
  · intro p outsideFrame outsideResult
    have unchanged := written_outside (resultRegion c) destination (by change 32 ≤ 32; decide)
      word native.memory p outsideResult
    have gap : 48 ≤ (p - savedBase c).toNat :=
      (by decide : 48 ≤ 56).trans (caller_outside_delta _ frame p outsideFrame)
    exact unchanged.trans ((Crypto.P256.ModMul.X86_64.pushed_byte c p gap).trans
      (called.kept frame p outsideFrame))

end Discv5.Imported.Secp256k1PointAffine.X86_64
