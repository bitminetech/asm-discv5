import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerEffect
import ImportedProofs.Secp256k1PointAffine.RISCV64.ProductEntry
import Proofs.P256ModMul.RISCVResult

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModMul.RISCV64 (Invocation program resultRegion leftRegion rightRegion constantRegion stackRegion
  stableRegisters saveRegs encoded expected)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

set_option maxRecDepth 16000

theorem product_load {s : CPU} {base : Addr} (loaded : Loaded (familyAt base) s.mem) :
    Crypto.Poly1305.RISCV64.loaded Crypto.P256.ModMul.RISCV64.instructions (mulBase base) s := by
  have bytes := loaded.bytes .multiply
  rw [multiply_address] at bytes
  exact bytes

set_option maxRecDepth 16000 in
theorem product_core {base : Addr} {thin live : CPU} (inv : Invocation (mulBase base))
    (entry : inv.cpu = thin) (matchLive : OctetAgreement thin live) (rights : RightsLift thin.mem live.mem)
    (image : Loaded (familyAt base) thin.mem) :
    ∃ t, Replay (familyAt base) live (Crypto.Poly1305.RISCV64.observations program thin) t ∧
      Crypto.P256.ModMul.RISCV64.Result inv (Crypto.Poly1305.RISCV64.execute program thin) ∧
      OctetAgreement (Crypto.Poly1305.RISCV64.execute program thin) t ∧
      ∀ p, ¬(stackRegion thin).Contains p → ¬(resultRegion thin).Contains p →
        t.mem.cells p = live.mem.cells p := by
  have enough : inv.cpu.mem.canExec (mulBase base) (byteLength Crypto.P256.ModMul.RISCV64.instructions) = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hit
    exact (allPerm_true_iff _ _ _ _).mp inv.executable i (by change _ < byteLength Crypto.P256.ModMul.RISCV64.instructions + 2; omega)
  have code : CodeGrants Crypto.P256.ModMul.RISCV64.instructions (mulBase base) inv.cpu := ⟨inv.codeAlign, enough⟩
  have pc : inv.cpu.pc = mulBase base + BitVec.ofNat 64 0 := by simpa using inv.pc
  obtain ⟨events, proof⟩ := Crypto.Poly1305.RISCV64.fragment_replay Crypto.P256.ModMul.RISCV64.image_checked pc inv.code code
    (Crypto.P256.ModMul.RISCV64.call_grants inv.cpu inv.data)
  have result := Crypto.P256.ModMul.RISCV64.result_from_agreement inv proof (BorrowAgreement.refl _ _)
  have owned := proof.borrowed_accesses inv.permissions
  have thinReplay : Crypto.Poly1305.RISCV64.Replay Crypto.P256.ModMul.RISCV64.instructions
      (mulBase base) thin program events (Crypto.Poly1305.RISCV64.execute program thin) := entry ▸ proof
  rw [← multiply_address] at thinReplay
  have linked := Crypto.P256.ModPow.RISCV64.lift_product (base := powBase base) (Loaded.child image) thinReplay
  have observed : events = Crypto.Poly1305.RISCV64.observations program thin := by
    simpa only [entry] using proof.observations_eq
  obtain ⟨out, native, matchResult⟩ := replay_transport linked matchLive rights
  refine ⟨out, ?_, ?_, matchResult, ?_⟩
  · rw [← observed]
    exact lift_child native
  · simpa only [entry] using result
  · intro p noStack noOutput
    apply replay_frame native p
    intro step listed a seen writes
    have h := (owned step listed a seen).2.1 p (write_event writes)
    rw [entry] at h
    exact h.elim noOutput noStack

theorem product_value {base : Addr} {inv : Invocation base} {out : CPU} (result : Crypto.P256.ModMul.RISCV64.Result inv out) :
    (readLimbs out.mem (resultRegion inv.cpu).base).value =
      Crypto.P256.ModMul.referenceValue (readLimbs inv.cpu.mem (constantRegion inv.cpu).base).value
        (readLimbs inv.cpu.mem (leftRegion inv.cpu).base).value
        (readLimbs inv.cpu.mem (rightRegion inv.cpu).base).value := by
  let m := (readLimbs inv.cpu.mem (constantRegion inv.cpu).base).value
  let a := (readLimbs inv.cpu.mem (leftRegion inv.cpu).base).value
  let b := (readLimbs inv.cpu.mem (rightRegion inv.cpu).base).value
  have mBound : m < 256 ^ 32 := (readLimbs _ _).value_lt
  have aBound : a < 256 ^ 32 := (readLimbs _ _).value_lt
  have bBound : b < 256 ^ 32 := (readLimbs _ _).value_lt
  have outBound : (readLimbs out.mem (resultRegion inv.cpu).base).value < 256 ^ 32 := (readLimbs _ _).value_lt
  have valueBound : Crypto.P256.ModMul.referenceValue m a b < 256 ^ 32 :=
    (Crypto.P256.ModPow.RISCV64.ref_bound m a b inv.constants.positive).trans mBound
  have h := congrArg ofLE result.output
  change ofLE (toLE 32 (readLimbs out.mem (resultRegion inv.cpu).base).value) =
    ofLE (Crypto.P256.ModMul.referenceBytes (toLE 32 m) (toLE 32 a) (toLE 32 b)) at h
  simpa only [Crypto.P256.ModMul.referenceBytes, ofLE_toLE,
    Nat.mod_eq_of_lt mBound, Nat.mod_eq_of_lt aBound, Nat.mod_eq_of_lt bBound,
    Nat.mod_eq_of_lt outBound, Nat.mod_eq_of_lt valueBound] using h

end Discv5.Imported.Secp256k1PointAffine.RISCV64
