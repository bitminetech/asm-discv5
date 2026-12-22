import Proofs.Discv5IDVerifyX86SupplierGeometry

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Crypto.Secp256k1.Verify (ClearRange Space Within work)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

open Crypto.Secp256k1
open Crypto.Secp256k1.LiftX.X86_64 (stackBuffer outputBuffer inputBuffer returnBuffer
  modulusTable sevenTable exponentTable targetOffset linkOffset powerBase)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.P256.ModMul.X86_64 (readLimbs)
attribute [local irreducible] liftStart framed

structure LiftTable (base : Val) (m : Mem) : Prop where
  primeWord : (readLimbs m (modulusTable base).base).value = LiftX.prime
  inverseWord : (m.readSize .q ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs m ((modulusTable base).base + 40#64)).value =
    Crypto.P256.ModPow.encodeMont LiftX.prime 1
  rSquared : (readLimbs m ((modulusTable base).base + 72#64)).value =
    Crypto.P256.ModMul.radix ^ 2 % LiftX.prime
  sevenWord : (readLimbs m (sevenTable base).base).value = LiftX.montgomery 7
  exponentWord : (readLimbs m (exponentTable base).base).value = LiftX.exponent

private theorem lift_sites : ∀ i : LiftX.CallIndex,
    1136 + linkOffset i < 6552 ∧ 1136 + targetOffset i < 6552 := by
  decide +kernel

namespace Access
variable {s : Cpu} {a : Authority} (h : Access s a)
include h

theorem lift_site (k : Nat) (fit : 1136 + k < 6552) :
    canonical (liftBase s.rip + BitVec.ofNat 64 k) = true := by
  change canonical (s.rip + BitVec.ofNat 64 1136 + BitVec.ofNat 64 k) = true
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.target _ fit

theorem lift_entry (table : LiftTable (liftBase s.rip) (liftStart s).mem) :
    LiftX.X86_64.Invocation (liftBase s.rip) a (liftStart s) := by
  have l := h.launch
  have x := h.stack_slice 448 464 (by decide)
  have y := h.stack_slice 920 96 (by decide)
  have z := h.stack_slice 912 8 (by decide)
  have m := h.image_slice 6088 104 (by decide)
  have v := h.image_slice 6392 32 (by decide)
  have e := h.image_slice 6456 32 (by decide)
  have apart {r t : Region} (one : Within r (stack s)) (two : Within t (linked s)) :
      r.Disjoint t := fun p hit => h.stackCode p ⟨one p hit.1,two p hit.2⟩
  have room := h.room
  have aligned := h.aligned
  have saved := l.called
  refine ⟨saved.target,saved.live,?_,?_,?_,h.lift_site 3488 (by decide),
    fun i => h.lift_site _ (lift_sites i).1,fun i => h.lift_site _ (lift_sites i).2,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    h.lifted_code,h.lift_rights,?_,?_,table.primeWord,table.inverseWord,
    table.oneWord,table.rSquared,table.sevenWord,table.exponentWord⟩
  · rw [l.sp,localSP]; bv_omega
  · rw [l.sp,localSP]; bv_omega
  · rw [returnBuffer]
    change canonical ((liftStart s).mem.readSize .q ((liftStart s).regs.get .rsp)) = true
    rw [saved.link,BitVec.add_assoc]
    exact h.target 48 (by decide)
  · rw [l.input]; exact h.keyAligned
  · rw [l.output]
    change (s.regs.get .rsp - 888#64 + 0#64).toNat % 8 = 0
    bv_omega
  · rw [l.input]; exact ⟨h.key.valid,h.key.grant⟩
  · rw [h.liftOutput]; exact y.2.1
  · rw [h.liftOutput]; exact y.1
  · rw [h.liftStack]; exact x.1
  · rw [h.liftStack]; exact x.2.1
  · rw [h.liftLink]; exact z.1
  · rw [liftPrime]; exact m.1
  · rw [liftExponent]; exact e.1
  · rw [liftSeven]; exact v.1
  · rw [h.liftStack,liftSeven]; exact apart x.2.2 v.2
  · rw [h.liftOutput,liftSeven]; exact apart y.2.2 v.2
  · rw [h.liftStack,l.input]; exact fun p hit => h.stackInput p ⟨x.2.2 p hit.1,hit.2⟩
  · rw [h.liftStack,h.liftOutput]
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.valid (by decide) (by change 920 + 96 ≤ 1808; decide)
  · rw [h.liftStack,liftPrime]; exact apart x.2.2 m.2
  · rw [h.liftStack,liftExponent]; exact apart x.2.2 e.2
  · rw [h.liftStack,h.liftLink]
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.valid (by decide) (by change 912 + 8 ≤ 1808; decide)
  · rw [h.liftOutput,h.liftLink]
    have d := regionSlices_disjoint _ 912 8 920 96 h.stackRead.valid
      (by decide) (by change 920 + 96 ≤ 1808; decide)
    exact fun p hit => d p hit.symm
  · rw [h.liftOutput,liftPrime]; exact apart y.2.2 m.2
  · rw [h.liftOutput,liftExponent]; exact apart y.2.2 e.2
  · rw [h.liftOutput,l.input]; exact fun p hit => h.stackInput p ⟨y.2.2 p hit.1,hit.2⟩
  · exact (full_inside h.text.valid (.lift .power)).valid
  · exact (full_inside h.text.valid (.lift (.field .mul))).valid

end Access
end Discv5.IDVerify.Supplier.X86_64
