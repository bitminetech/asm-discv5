import ImportedProofs.Secp256k1PointAffine.ARM64.Code
import Proofs.P256ModPow.ARMExit

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (popLocal popLocal_effect)
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code restored_register savedRegister)

structure ExitGrants (s : Arm64.State) : Prop where
  aligned : (s.sp + 64#64) &&& 15#64 = 0#64
  readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Exited (s t : Arm64.State) : Prop where
  memory : t.mem = s.mem
  stack : t.sp = s.sp + 160#64
  status : t.status = s.status
  pc : t.pc = s.mem.read64 (s.sp + 72#64)
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val))

theorem exit_effect (s : Arm64.State) (grants : ExitGrants s) : Exited s (runDecoded exit s) := by
  let popped := runDecoded popLocal s
  have memory : popped.mem = s.mem := by unfold popped; rw [popLocal_effect]; rfl
  have sp : popped.sp = s.sp + 64#64 := by unfold popped; rw [popLocal_effect]; rfl
  have status : popped.status = s.status := by unfold popped; rw [popLocal_effect]; rfl
  have aligned : popped.spAligned = true := by
    change (popped.sp &&& 15#64 == 0#64) = true
    rw [sp, grants.aligned]
    rfl
  have readable (i : Fin 12) : popped.mem.canRead (popped.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [memory, sp]
    exact grants.readable i
  rw [show exit = popLocal ++ restoreCode 96#64 from rfl, run_append]
  change Exited s (runDecoded (restoreCode 96#64) popped)
  rw [return_code _ _ aligned readable]
  constructor
  · exact memory
  · change popped.sp + 96#64 = _
    rw [sp, BitVec.add_assoc]
    rfl
  · exact status
  · change popped.mem.read64 (popped.sp + 8#64) = _
    rw [memory, sp, BitVec.add_assoc]
    rfl
  · intro i
    rw [restored_register popped 96#64 i, memory, sp]

end Discv5.Imported.Secp256k1PointAffine.ARM64
