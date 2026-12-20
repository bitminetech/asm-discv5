import ImportedProofs.Secp256k1Sign.RecordChangeTransfer

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)

def Retained (live : Address → Prop) (source target : ReadByte) : Prop :=
  ∀ q, live q → target q = source q

def covers (live : Address → Prop) (base : Address) (n : Nat) :=
  ∀ i < n, live (base + BitVec.ofNat 64 i)

variable {live keep : Address → Prop} {source middle target : ReadByte}
    {base dst : Address} {m n : Arm64.Memory}

theorem Retained.trans (h : Retained live source middle) (k : Retained live middle target) :
    Retained live source target := fun q hq => (k q hq).trans (h q hq)

theorem Retained.restrict (h : Retained live source target) (sub : ∀ q, keep q → live q) :
    Retained keep source target := fun q hq => h q (sub q hq)

theorem Retained.word (h : Retained live m.read8 n.read8) (span : covers live base 8) :
    n.read64 base = m.read64 base := by
  unfold Arm64.Memory.read64
  rw [h _ (span 0 (by decide)),
    h _ (span 1 (by decide)),
    h _ (span 2 (by decide)),
    h _ (span 3 (by decide)),
    h _ (span 4 (by decide)),
    h _ (span 5 (by decide)),
    h _ (span 6 (by decide)),
    h _ (span 7 (by decide))]

theorem Retained.snapshot (h : Retained live source target) (span : covers live base 1544)
    {before : StateBytes} (backup : Snapshot before (window source base)) :
    Snapshot before (window target base) :=
  fun i hi => (h _ (span i hi)).trans (backup i hi)

theorem Retained.state (h : Retained live source target) (span : covers live base 2096) :
    Same (window target base) (window source base) :=
  fun i hi => h _ (span i hi)

theorem Transfer.retains {physical : Address → Address}
    (copy : Transfer physical source target dst base)
    (off : ∀ q, live q → ∀ j < 1544, physical q ≠ physical (dst + BitVec.ofNat 64 j)) :
    Retained live source target := fun q hq => copy.frame q (off q hq)

theorem Retained.store (m : Arm64.Memory) (base value : Address)
    (off : ∀ q, live q → ∀ j : Fin 8, q ≠ base + BitVec.ofNat 64 j.val) :
    Retained live m.read8 (m.write64 base value).read8 := by
  intro q hq
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  exact off q hq

end Discv5.RecordBuild.Change
