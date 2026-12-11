import Proofs.Discv5NodeAddRISCV64SafetyReplay
import Requirements.Discv5NodeAddRISCV64

namespace Discv5.NodeAdd.RISCV64

open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

def CertifiedPrefixes : Prop :=
  ∀ (p : Placement) (s : Machine) (base : Address) enr, Entry p s base enr →
    ∃ t trace, SafeReplay p s base s trace t ∧ t.regs.get? .PC = some (continuation s)

theorem memorySafety_of_certificates (certified : CertifiedPrefixes) : requirements.memorySafety := by
  intro p s base u enr pre entry raw
  obtain ⟨t, trace, complete, returned⟩ := certified p s base enr entry
  obtain ⟨⟨stack, frame⟩, grants, progress⟩ := complete.prefixSafety returned raw
  exact ⟨stack, grants, frame, progress⟩

theorem effects_of_certificates (certified : CertifiedPrefixes) : requirements.effects := by
  intro p s base u enr pre entry raw
  exact (memorySafety_of_certificates certified p s base u enr pre entry raw).2.2.1.1.1

end Discv5.NodeAdd.RISCV64
