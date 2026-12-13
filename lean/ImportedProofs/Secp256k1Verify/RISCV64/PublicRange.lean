import ImportedProofs.Secp256k1Verify.RISCV64.RGate
import ImportedProofs.Secp256k1Verify.RISCV64.PublicIO

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access Reg reg_zero)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModPow.RISCV64 (run read_limbs_of_agreement)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.RISCV64 (stepBound)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem r_bound_public {s t : CPU} (pc : s.pc = t.pc) (ptr : s.reg 25 = t.reg 25) :
    observations rBoundGate s = observations rBoundGate t := by
  have flow : PublicFlow [0,25] s t := by
    refine ⟨pc, ?_⟩
    intro r seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · rw [reg_zero,reg_zero]
    · exact ptr
  exact terminal_trace flow (by decide +kernel) (fun _ => rfl)

theorem SamePublic.r_gate {s t a b : CPU} (same : SamePublic s t)
    (h : CallableEntry s) (k : CallableEntry t) {x y : List (List Access)}
    (left : RGateTrace s a x) (right : RGateTrace t b y) : x = y := by
  obtain ⟨e, retA, liftA, keyA, dataA, pcA, ptrA, rfl⟩ := left
  obtain ⟨f, retB, liftB, keyB, dataB, pcB, ptrB, rfl⟩ := right
  have lifted := same.lift_trace h k retA retB liftA liftB
  have readers := same.read_r retA retB keyA keyB
  have test := zero_gate_public 0x584#64
    (dataA.pc.trans ((congrArg (· + 0x17e#64) same.pc).trans dataB.pc.symm))
  change observations rZeroGate (loadedR a) = observations rZeroGate (loadedR b) at test
  have checked := r_bound_public (pcA.trans ((congrArg (· + 0x18e#64) same.pc).trans pcB.symm))
    (ptrA.trans ((congrArg (· + 0x1820#64) same.pc).trans ptrB.symm))
  rw [lifted,readers,test,checked]

end Discv5.Imported.Secp256k1Verify.RISCV64
