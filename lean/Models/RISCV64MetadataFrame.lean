import Models.RISCV64RAMFrame

namespace Discv5.RISCV64.LinuxRAM

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline

/-- RAM bytes outside the named ordinary backing set are stable throughout
  a call. The OS keeps page tables and other mapping metadata in that frame.
  Shell transcripts can compare different private receive writes. Equality
  on leased code and read locations is a separate shell invariant. -/
def MetadataFrame (ordinary : Address → Prop) (before after : RAMMachine) : Prop :=
  ∀ p, ¬ordinary p → after.mem[p.toNat]? = before.mem[p.toNat]?

theorem MetadataFrame.refl (ordinary : Address → Prop) (s : RAMMachine) : MetadataFrame ordinary s s :=
  fun _ _ => rfl

theorem MetadataFrame.trans {ordinary : Address → Prop} {s t u : RAMMachine}
    (left : MetadataFrame ordinary s t) (right : MetadataFrame ordinary t u) : MetadataFrame ordinary s u :=
  fun p metadata => (right p metadata).trans (left p metadata)

theorem MetadataFrame.same {ordinary : Address → Prop} {s t : RAMMachine}
    (same : t.mem = s.mem) : MetadataFrame ordinary s t := by
  intro p _
  rw [same]

theorem MetadataFrame.insert {ordinary : Address → Prop} {s : RAMMachine} {a : Address}
    (ordinaryByte : ordinary a) (byte : BitVec 8) :
    MetadataFrame ordinary s { s with mem := s.mem.insert a.toNat byte } :=
  (RAMFrame.insert (s := s) ordinaryByte byte).outside

end Discv5.RISCV64.LinuxRAM
