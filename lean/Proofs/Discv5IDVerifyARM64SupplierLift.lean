import Proofs.Discv5IDVerifyARM64SupplierLiftTable

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint)
open Crypto.Secp256k1.Verify.ARM64 (privateStack borrowScope frame keyBuffer messageBuffer
  signatureBuffer resultBuffer localSP)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Discv5.IDVerify.ARM64
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_readable viewMemory_writable)
open Discv5.Imported

set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

variable {layout : LinkLayout} {s t u : State} {base : Addr}

open Crypto.Secp256k1.Verify.ARM64 (framed liftBase liftStart pointed_effect primePool)
open Crypto.Secp256k1.LiftX.ARM64 (inputBuffer outputBuffer stackBuffer modulusTable
  sevenTable exponentTable powerBase)
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.Secp256k1.Verify (Within)
open Crypto.Secp256k1.LiftX (exponent montgomery)
open Crypto.Secp256k1.PointAdd (prime)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)


theorem Site.lift (z : Site base t) (table : LiftTable t.mem (primePool base)) :
    Crypto.Secp256k1.LiftX.ARM64.Invocation (liftBase base) (liftStart t) := by
  have call := z.launch.called
  have args := pointed_effect z.launch.initial
  have sp : (liftStart t).sp = localSP t := call.stack.trans args.stack
  have align := z.aligned
  have aligned := z.geom.space.aligned
  have p := lift_modulus base
  have seven := lift_seven base
  have e := lift_power base
  have v := z.access.workspace.toReadable.valid
  have small : 448 + 480 ≤ (privateStack t).bytes := by change 448 + 480 ≤ 1856; decide
  have large : 928 + 96 ≤ (privateStack t).bytes := by change 928 + 96 ≤ 1856; decide
  have stack : Within (stackBuffer (liftStart t)) (privateStack t) := by
    rw [z.lift_stack]
    exact regionSlice_inside _ _ _ v small
  have out : Within (outputBuffer (liftStart t)) (privateStack t) := by
    rw [z.lift_output]
    exact regionSlice_inside _ _ _ v large
  have tab := table.transfer (n := (liftStart t).mem) z.loaded.table.valid
    (fun q h => by rw [z.lift_memory]; exact z.pool_kept q h)
  have mem := z.lift_memory
  have key := z.access.key
  refine ⟨call.target,?_,call.live.trans args.live,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_⟩
  · change (base + 800#64).toNat % 4 = 0
    bv_omega
  · rw [sp]; have := z.geom.space.lower; omega
  · rw [sp]; exact aligned
  · rw [call.link]
    change (base + 60#64 + 4#64).toNat % 4 = 0
    bv_omega
  · rw [z.lift_input]; exact z.input
  · rw [z.lift_output]
    change (t.sp - 1856#64 + 928#64).toNat % 8 = 0
    have := z.geom.aligned
    bv_omega
  · rw [p]; change (base + 4688#64 + 0#64).toNat % 8 = 0; bv_omega
  · rw [seven]; change (base + 4688#64 + 304#64).toNat % 8 = 0; bv_omega
  · rw [e]; change (base + 4688#64 + 368#64).toNat % 8 = 0; bv_omega
  · rw [mem,z.lift_input]
    exact ⟨key.valid,fun q h => Crypto.Secp256k1.Verify.ARM64.frame_can_read z.launch.initial
      q 1 (key.bytes q h)⟩
  · rw [mem,z.lift_output]; exact (z.stack_access 928 96 large).2
  · rw [mem,z.lift_output]; exact (z.stack_access 928 96 large).1
  · rw [mem,z.lift_stack]; exact (z.stack_access 448 480 small).1
  · rw [mem,z.lift_stack]; exact (z.stack_access 448 480 small).2
  · rw [mem,p]; exact z.pool_read 0 104 (by decide)
  · rw [mem,e]; exact z.pool_read 368 32 (by decide)
  · rw [mem,seven]; exact z.pool_read 304 32 (by decide)
  · rw [seven]; exact stack.away (z.pool_clear 304 32 (by decide))
  · rw [seven]; exact out.away (z.pool_clear 304 32 (by decide))
  · rw [z.lift_input]; exact stack.away z.geom.key
  · rw [z.lift_stack,z.lift_output]
    exact regionSlices_disjoint _ 448 480 928 96 v (by decide) large
  · rw [p]; exact stack.away (z.pool_clear 0 104 (by decide))
  · rw [e]; exact stack.away (z.pool_clear 368 32 (by decide))
  · rw [p]; exact out.away (z.pool_clear 0 104 (by decide))
  · rw [e]; exact out.away (z.pool_clear 368 32 (by decide))
  · rw [z.lift_input]; exact out.away z.geom.key
  · rw [lift_power_text]; exact z.text_valid (.lift .power) trivial
  · rw [lift_mul_text]; exact z.text_valid (.lift (.field .mul)) trivial
  · rw [lift_power_text]; exact stack.away (z.text_apart _)
  · rw [lift_mul_text]; exact stack.away (z.text_apart _)
  · rw [mem]; exact fun i => z.framed_code (.lift i) trivial
  · rw [p]; simp only [regionSlice,BitVec.add_zero]; exact tab.modulus
  · rw [p]; simp only [regionSlice,BitVec.add_zero]; exact tab.inverse
  · rw [p]; simp only [regionSlice,BitVec.add_zero]; exact tab.one
  · rw [p]; simp only [regionSlice,BitVec.add_zero]; exact tab.square
  · rw [seven]; exact tab.seven
  · rw [e]; exact tab.power

end Discv5.IDVerify.Supplier.ARM64
