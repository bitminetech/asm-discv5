import Proofs.Discv5IDVerifyRISCV64SupplierPermissions

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_outside_delta)
set_option maxHeartbeats 5500000
set_option maxRecDepth 35000

open Crypto.Secp256k1.Verify (ClearRange Space Within work slotAt)
open Crypto.Secp256k1.Verify.RISCV64 (frame Initial framed framed_outside Launch liftStart localSP liftBase
  pointed_effect keyBuffer resultBuffer signatureBuffer messageBuffer)
open Crypto.Secp256k1
open Crypto.Secp256k1.LiftX.RISCV64 (stackBuffer outputBuffer inputBuffer modulusTable sevenTable exponentTable)
open Crypto.HMACSHA256 (regionSlices_disjoint)
attribute [local irreducible] liftStart framed

open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure LiftTable (base : Addr) (m : Memory) : Prop where
  primeWord : (readLimbs m (modulusTable base).base).value = LiftX.prime
  inverseWord : (m.read64 ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs m ((modulusTable base).base + 40#64)).value =
    Crypto.P256.ModPow.encodeMont LiftX.prime 1
  rSquared : (readLimbs m ((modulusTable base).base + 72#64)).value =
    Crypto.P256.ModMul.radix ^ 2 % LiftX.prime
  sevenWord : (readLimbs m (sevenTable base).base).value = LiftX.montgomery 7
  exponentWord : (readLimbs m (exponentTable base).base).value = LiftX.exponent

private theorem liftPrime {s : CPU} : modulusTable (liftBase s.pc) =
    regionSlice (linked s) 6072 104 := by
  unfold modulusTable liftBase regionSlice linked
  rw [BitVec.add_assoc]
  rfl

private theorem liftSeven {s : CPU} : sevenTable (liftBase s.pc) =
    regionSlice (linked s) 6376 32 := by
  unfold sevenTable liftBase regionSlice linked
  rw [BitVec.add_assoc]
  rfl

private theorem liftExponent {s : CPU} : exponentTable (liftBase s.pc) =
    regionSlice (linked s) 6440 32 := by
  unfold exponentTable liftBase regionSlice linked
  rw [BitVec.add_assoc]
  rfl

theorem CallableEntry.lift_entry {s : CPU} (c : CallableEntry s)
    (table : LiftTable (liftBase s.pc) (liftStart s).mem) :
    LiftX.RISCV64.Invocation (liftBase s.pc) (liftStart s) := by
  have h := c.geometry
  have l := h.launch
  have x := h.stack_slice 448 544 (by decide) (by decide)
  have y := h.stack_slice 992 96 (by decide) (by decide)
  have m := h.image_slice 6072 104 (by decide) (by decide)
  have v := h.image_slice 6376 32 (by decide) (by decide)
  have e := h.image_slice 6440 32 (by decide) (by decide)
  have apart {r t : Region} (one : Within r (stack s)) (two : Within t (linked s)) :
      r.Disjoint t := fun p hit => h.stackImage p ⟨one p hit.1,two p hit.2⟩
  have link : ((liftStart s).reg 1).toNat % 2 = 0 := by
    rw [l.called.link]
    have aligned : s.pc.toNat % 2 = 0 := (h.executable .main).align
    change (s.pc + 76#64 + 4#64).toNat % 2 = 0
    bv_omega
  refine ⟨l.called.target,(h.executable (.lift .wrapper)).align,?_,?_,link,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.loaded_lift,?_,
    h.exec (.lift .wrapper),?_,?_,?_,table.primeWord,table.inverseWord,
    table.oneWord,table.rSquared,table.sevenWord,table.exponentWord⟩
  · rw [l.sp]; exact Nat.le_trans (by decide : 544 ≤ 992) h.space.lower
  · rw [l.sp]; exact h.space.aligned
  · rw [l.input]; exact ⟨h.inputValid,h.keyAligned,fun p hit => h.read (h.inputRead p hit)⟩
  · rw [h.liftOutput]; exact y.2.1
  · rw [h.liftOutput]; exact y.1
  · rw [h.liftStack]; exact x.1
  · rw [h.liftStack]; exact x.2.1
  · rw [liftPrime]; exact m.1
  · rw [liftExponent]; exact e.1
  · rw [liftSeven]; exact v.1
  · rw [h.liftStack,liftSeven]; exact apart x.2.2 v.2
  · rw [h.liftOutput,liftSeven]; exact apart y.2.2 v.2
  · rw [h.liftStack,l.input]; exact fun p hit => h.stackInput p ⟨x.2.2 p hit.1,hit.2⟩
  · rw [h.liftStack,h.liftOutput]
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change 992 + 96 ≤ 1936; decide)
  · rw [h.liftStack,liftPrime]; exact apart x.2.2 m.2
  · rw [h.liftStack,liftExponent]; exact apart x.2.2 e.2
  · rw [h.liftOutput,liftPrime]; exact apart y.2.2 m.2
  · rw [h.liftOutput,liftExponent]; exact apart y.2.2 e.2
  · rw [h.liftOutput,l.input]; exact fun p hit => h.stackInput p ⟨y.2.2 p hit.1,hit.2⟩
  · exact fun op => h.exec (.lift (.field op))
  · intro r
    cases r with
    | power => exact h.code_valid (.lift .power)
    | multiply => exact h.code_valid (.lift (.field .mul))
  · intro r
    cases r with
    | power => exact (h.executable (.lift .power)).align
    | multiply => exact (h.executable (.lift (.field .mul))).align
  · intro r
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    rw [l.replay.keeps_permissions]
    cases r with
    | power => exact (allPerm_true_iff _ _ _ _).mp (c.fetch (.lift .power)) i hi
    | multiply => exact (allPerm_true_iff _ _ _ _).mp (c.fetch (.lift (.field .mul))) i hi

end Discv5.IDVerify.Supplier.RISCV64
