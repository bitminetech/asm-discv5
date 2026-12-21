import ImportedProofs.Secp256k1Sign.InitLimitInput

namespace Discv5.Init

open Discv5.Baseline (Address)
open Arm64 (Memory)
open Crypto.ARM64.Imported (read8_write64_outside_ne)

def ApartStage (q p : Address) := ∀ i < 2096, q ≠ p + BitVec.ofNat 64 i

variable {q p : Address}

theorem ApartStage.word (h : ApartStage q p) (m : Memory) (k : Nat)
    (fit : k + 8 ≤ 2096) (v : Address) :
    (m.write64 (p + BitVec.ofNat 64 k) v).read8 q = m.read8 q := by
  apply read8_write64_outside_ne
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h _ (by omega)

theorem ApartStage.limits (h : ApartStage q p) (m : Memory) (a : Config) :
    (throughIPv6 m p a).read8 q = m.read8 q := by
  unfold throughIPv6 throughIPv4 throughTable throughBucket throughSeq
  refine (h.word _ 2080 (by decide) _).trans ?_
  refine (h.word _ 2072 (by decide) _).trans ?_
  refine (h.word _ 2064 (by decide) _).trans ?_
  refine (h.word _ 2056 (by decide) _).trans ?_
  refine (h.word _ 104 (by decide) _).trans ?_
  rfl

theorem ApartStage.flagged (h : ApartStage q p) (m : Memory) (a : Config) :
    (limitStores m p a).read8 q = m.read8 q :=
  (h.word (throughIPv6 m p a) 2088 (by decide) (flag a.limitLan.toBitVec)).trans (h.limits m a)

theorem ApartStage.timers (h : ApartStage q p) (m : Memory) (a : Config) :
    (clockStores m p a).read8 q = m.read8 q :=
  (h.word _ 160 (by decide) _).trans (h.word m 152 (by decide) a.now.toBitVec)

end Discv5.Init
