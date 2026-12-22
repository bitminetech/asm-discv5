import ImportedProofs.Secp256k1Sign.StepClockData
import ImportedProofs.Secp256k1Sign.InitSeed

namespace Discv5.Step

open Arm64 (Memory)
open Zero.ARM64 (Within)
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Init (Slice octet)

structure SeedInput (m : Memory) (p q : Word) (i : Input) : Prop where
  key : Slice m p 32 (octet i.key.toArray)
  entropy : Slice m q 32 (octet i.tick.entropy.toArray)

structure ClockInput (m : Memory) (state tick : Word) (i : Input) : Prop where
  prior : m.read64 (state+152) = i.prior
  sample : m.read64 tick = i.tick.now
  seed : SeedInput m (state+112) (tick+8) i

def SeedBytes (p q x : Word) := Within p 32 x ∨ Within q 32 x

structure SeedSpace (state tick scratch : Word) : Prop where
  key : ∀ x, Within (state+112) 32 x → ¬Within scratch 32 x
  entropy : ∀ x, Within (tick+8) 32 x → ¬Within (state+152) 8 x ∧ ¬Within scratch 32 x

variable {m n : Memory} {p q state tick scratch actions time : Word} {i : Input}

theorem SeedInput.keep (h : SeedInput m p q i)
    (same : ∀ x, SeedBytes p q x → n.read8 x = m.read8 x) : SeedInput n p q i := by
  constructor
  · intro j hj
    exact (same _ (.inl ⟨j,hj,rfl⟩)).trans (h.key j hj)
  · intro j hj
    exact (same _ (.inr ⟨j,hj,rfl⟩)).trans (h.entropy j hj)

theorem ClockInput.after (h : ClockInput m state tick i) (apart : SeedSpace state tick scratch) :
    SeedInput (clockMemory m state scratch actions time) (state+112) (tick+8) i := by
  apply h.seed.keep
  intro x hx
  apply read8_of_cell
  apply clock_outside
  · rcases hx with ⟨j,hj,rfl⟩ | ent
    · rintro ⟨k,hk,eq⟩
      have a : (BitVec.ofNat 64 j).toNat = j := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      have b : (BitVec.ofNat 64 k).toNat = k := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      bv_omega
    · exact (apart.entropy x ent).1
  · exact hx.elim (apart.key x) (fun ent => (apart.entropy x ent).2)

end Discv5.Step
