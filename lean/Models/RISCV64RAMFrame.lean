import Models.RISCV64LinuxRAM

namespace Discv5.RISCV64.LinuxRAM

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline

/-- Stores and peer writes can update ordinary bytes. They preserve all
    existing mappings, including cells containing zero. Sail's readByte
    distinguishes an absent cell from a stored zero. -/
structure RAMCells (ordinary : Address → Prop) (before after : Std.ExtHashMap Nat (BitVec 8)) : Prop where
  outside : ∀ p, ¬ordinary p → after[p.toNat]? = before[p.toNat]?
  present : ∀ p : Address, before[p.toNat]?.isSome → after[p.toNat]?.isSome

instance {ordinary : Address → Prop} {before after} :
    CoeFun (RAMCells ordinary before after) (fun _ => ∀ p, ¬ordinary p → after[p.toNat]? = before[p.toNat]?) :=
  ⟨RAMCells.outside⟩

abbrev RAMFrame (ordinary : Address → Prop) (before after : RAMMachine) : Prop :=
  RAMCells ordinary before.mem after.mem

theorem RAMFrame.widen {small big : Address → Prop} {s t : RAMMachine}
    (h : RAMFrame small s t) (sub : ∀ p, small p → big p) : RAMFrame big s t :=
  ⟨fun p away => h p (fun a => away (sub p a)),h.present⟩

/-- The target's virtual grant is attached to this exact physical address. -/
def ReadAt (mapping : LinuxMapping) (s : RAMMachine) (virtual physical : Address)
    (width : Nat) (access : MemoryAccessType mem_payload) : Prop :=
  (translateAddr (.Virtaddr virtual) access).run s = .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s ∧
    (mem_read access .PBMT_PMA (.Physaddr physical) width false false false).run s =
      .ok (.Ok (mappedBytes mapping virtual width)) s

theorem ReadAt.ordinary {mapping : LinuxMapping} {s : RAMMachine} {v p : Address} {w : Nat}
    {access : MemoryAccessType mem_payload} (atBacking : ReadAt mapping s v p w access) :
    OrdinaryRead mapping s v w access := ⟨p, atBacking⟩

theorem RAMFrame.refl (ordinary : Address → Prop) (s : RAMMachine) : RAMFrame ordinary s s :=
  ⟨fun _ _ => rfl,fun _ h => h⟩

theorem RAMFrame.trans {ordinary : Address → Prop} {s t u : RAMMachine}
    (left : RAMFrame ordinary s t) (right : RAMFrame ordinary t u) : RAMFrame ordinary s u :=
  ⟨fun p metadata => (right p metadata).trans (left p metadata),
   fun p h => right.present p (left.present p h)⟩

theorem RAMFrame.same {ordinary : Address → Prop} {s t : RAMMachine}
    (same : t.mem = s.mem) : RAMFrame ordinary s t := by
  constructor <;> intro p h <;> rw [same]
  exact h

theorem RAMFrame.insert {ordinary : Address → Prop} {s : RAMMachine} {a : Address}
    (ordinaryByte : ordinary a) (byte : BitVec 8) :
    RAMFrame ordinary s { s with mem := s.mem.insert a.toNat byte } := by
  constructor
  · intro p metadata
    have apart : p.toNat ≠ a.toNat := fun eq => metadata (BitVec.eq_of_toNat_eq eq ▸ ordinaryByte)
    simp [Std.ExtHashMap.getElem?_insert, Ne.symm apart]
  · intro p h
    by_cases eq : a.toNat = p.toNat <;> simp [Std.ExtHashMap.getElem?_insert,eq,h]

end Discv5.RISCV64.LinuxRAM
