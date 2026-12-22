import ImportedProofs.Secp256k1Sign.StepSeed

namespace Discv5.Step

open Arm64 (Memory)
open Zero.ARM64 (Within)

structure ClockRegion (P : Word → Prop) (state tick : Word) : Prop where
  prior : ∀ j < 8, P (state+152+BitVec.ofNat 64 j)
  sample : ∀ j < 8, P (tick+BitVec.ofNat 64 j)
  seed : ∀ x, SeedBytes (state+112) (tick+8) x → P x

variable {P : Word → Prop} {m n : Memory} {state tick : Word} {i : Input}

theorem read_protected (same : ∀ a, P a → n.read8 a = m.read8 a)
    (p : Word) (protect : ∀ j < 8, P (p+BitVec.ofNat 64 j)) :
    n.read64 p = m.read64 p := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  have eq := congrArg (fun v : BitVec 8 => v.getLsbD (bit%8))
    (same _ (protect (bit/8) (by omega)))
  rw [← Crypto.HMACSHA256.ARM64.read64_byte n _ ⟨bit/8,by omega⟩,
      ← Crypto.HMACSHA256.ARM64.read64_byte m _ ⟨bit/8,by omega⟩] at eq
  simp only [BitVec.getLsbD_extractLsb',Nat.mod_lt bit (by decide : 0 < 8),
    decide_true,Bool.true_and,Nat.div_add_mod] at eq
  exact eq

theorem ClockInput.keep (h : ClockInput m state tick i) (reg : ClockRegion P state tick)
    (same : ∀ a, P a → n.read8 a = m.read8 a) : ClockInput n state tick i :=
  ⟨(read_protected same _ reg.prior).trans h.prior,
   (read_protected same _ reg.sample).trans h.sample,
   h.seed.keep (fun a ha => same a (reg.seed _ ha))⟩

end Discv5.Step
