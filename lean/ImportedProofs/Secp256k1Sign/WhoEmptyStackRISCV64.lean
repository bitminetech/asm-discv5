import ImportedProofs.Secp256k1Sign.WhoEmptyRegistersRISCV64
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

open Crypto.ARM64.Imported (read8_write64_outside_ne)

theorem stackOK (i : Nat) (hi : i < 13) :
    let q := 917504#64 + BitVec.ofNat 64 (i * 8)
    (Access.write q .double).permitted cpu.mem = true ∧
    (Access.read q .double).permitted cpu.mem = true ∧
    ∀ j < 8, ordinary (q + BitVec.ofNat 64 j) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · interval_cases i <;> decide +kernel
  · interval_cases i <;> decide +kernel
  · intro j hj
    change _ < 4194304
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,BitVec.toNat_add,BitVec.toNat_ofNat]
    change (917504 + (i * 8 + j) % 2^64) % 2^64 < 4194304
    omega

theorem outside (a : Addr) (off : a.toNat < 917504 ∨ 917608 ≤ a.toNat) :
    ∀ i < 104, a ≠ 917504#64 + BitVec.ofNat 64 i := by
  intro i hi eq
  subst a
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at off
  change (917504 + i % 2^64) % 2^64 < 917504 ∨ 917608 ≤ (917504 + i % 2^64) % 2^64 at off
  omega

theorem preserved (a : Addr) (off : a.toNat < 917504 ∨ 917608 ≤ a.toNat)
    (rs : List (Reg × Nat)) (m : Memory) (fits : ∀ r ∈ rs, r.2 < 13) :
    (rs.foldl (fun mem (r,i) => Width.double.store mem (917504#64 + BitVec.ofNat 64 (i * 8))
      (cpu.reg r)) m).read8 a = m.read8 a := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih _ (fun q h => fits q (List.mem_cons_of_mem _ h))]
    apply read8_write64_outside_ne
    intro j
    have bound := fits r (by simp)
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using outside a off (r.2 * 8 + j.val) (by omega)

theorem context_word (s : CPU)
    (data : ∀ a : Addr, a.toNat < 917504 → s.mem.read8 a = cpu.mem.read8 a) :
    s.mem.read64 393224 = 65536 := by
  have small (a : Addr) (h : a.toNat < 917504) : s.mem.read8 a = contents a :=
    (data a h).trans (cpu_byte a (Nat.lt_trans h (by decide : 917504 < total)))
  simp (disch := decide +kernel) only [Arm64.Memory.read64, small]
  rfl

end Discv5.OnWhoareyou.RISCV64.Example
