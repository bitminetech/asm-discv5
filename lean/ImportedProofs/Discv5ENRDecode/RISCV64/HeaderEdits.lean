import Equal.Discv5RLPHeaderRISCV64
import ImportedProofs.Discv5ReseedRISCV64.CopySchedule

set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

namespace Discv5.RLPHeader.RISCV64.Scheduled

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (Placement patchRAM virtualMemory)
open Discv5.StoreBE (bitCount)


open Discv5.Reseed.RISCV64
variable {layout : TranslatedMemory} {ram : Address → Prop}
  {p : Placement} {base : Address} {initial s t : Machine} {events : List Access}

structure Authority (layout : TranslatedMemory) (ram : Address → Prop)
    (p : Placement) (base : Address) (initial : Machine) : Prop where
  ordinary : ∀ a, ram a → p.ordinary a
  code : ∀ (w : PeerWrite layout ram) i, i < Image.riscv64Bytes.length →
    p.physical (base + BitVec.ofNat 64 i) ≠ w.physical
  data : ∀ (w : PeerWrite layout ram) a, (output initial).Contains a →
    p.physical a ≠ w.physical

theorem Authority.edits (auth : Authority layout ram p base initial)
    (history : List (Option (PeerWrite layout ram))) :
    ∃ d : Edit p base initial, ∀ m, d.atState m = applyHistory history m := by
  induction history with
  | nil => exact ⟨⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩, fun _ => rfl⟩
  | cons peer tail ih =>
    obtain ⟨d, same⟩ := ih
    cases peer with
    | none => exact ⟨d, same⟩
    | some w =>
      refine ⟨⟨fun m => (d.update m).insert w.physical.toNat w.byte, ?_, ?_⟩, ?_⟩
      · intro m ctx
        have c := d.stable m ctx
        refine ⟨⟨c.kept.protectedRegisters, c.kept.tags, c.kept.effects, c.kept.counter, c.kept.choice⟩,
          c.machine.trans (RAMFrame.insert (auth.ordinary _ w.writable) w.byte), ?_⟩
        intro i hi
        let a := base + BitVec.ofNat 64 i
        have ne : w.physical.toNat ≠ (p.physical a).toNat :=
          fun eq => auth.code w i hi (BitVec.eq_of_toNat_eq eq.symm)
        change ((d.update m.mem).insert w.physical.toNat w.byte)[(p.physical a).toNat]?.getD 0 = _
        rw [Std.ExtHashMap.getElem?_insert]
        simpa only [beq_iff_eq, if_neg ne] using c.code i hi
      · intro m a byte inside
        have ne : (p.physical a).toNat ≠ w.physical.toNat :=
          fun eq => auth.data w a inside (BitVec.eq_of_toNat_eq eq)
        dsimp only
        rw [d.commute _ _ _ inside]
        apply Std.ExtHashMap.ext_getElem?
        intro k
        simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq]
        by_cases h : w.physical.toNat = k
        · subst k
          simp [ne]
        · simp [h]
      · intro m
        rw [applyHistory, ← same]
        rfl

end Discv5.RLPHeader.RISCV64.Scheduled
