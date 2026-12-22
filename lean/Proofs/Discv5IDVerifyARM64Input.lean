import Proofs.Discv5IDVerifyARM64SupplierSerial

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset)
open Crypto.Secp256k1.Verify.ARM64 (privateStack resultBuffer borrowScope)

variable {base : Addr} {s t : State} {i : Input} {events : List InstructionObservation}

/-- The native verifier leaves the result allocation intact on key rejection.
    Its stack and a successful publication are the only permitted mutations. -/
theorem Serial.frame (run : Serial base i s events t)
    (p : Addr) (scratch : ¬ (privateStack s).Contains p)
    (result : reference i = .invalidKey ∨ ¬ (resultBuffer s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  by_cases hit : (resultBuffer s).Contains p
  · have bad := result.resolve_right (fun h => h hit)
    let a := s.readReg64 .x3
    have inside : a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 8 := hit
    let j : Fin 8 := ⟨p.toNat - a.toNat,by omega⟩
    have eq : a + BitVec.ofNat 64 j.val = p := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j.val < 2^64 by omega)]
      change (a.toNat + (p.toNat - a.toNat)) % 2^64 = p.toNat
      rw [Nat.add_sub_of_le inside.1,Nat.mod_eq_of_lt p.isLt]
    have same := run.answer.failure bad j
    rw [show s.readReg64 .x3 + BitVec.ofNat 64 j.val = p from eq] at same
    exact same
  · exact run.outside p (fun h => h.elim scratch hit)

end Discv5.IDVerify.Supplier.ARM64
