import ImportedProofs.Discv5ChallengeNew.RISCV64.EndpointSetup

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
open Discv5.Reseed.RISCV64 (read64_of_bytes)

def cell (s : CPU) (i : Nat) : Addr := s.reg 11 + BitVec.ofNat 64 i
def part (s : CPU) (offset width : Nat) : Region := ⟨cell s offset, width⟩

theorem cell_at (s : CPU) (offset i : Nat) :
    cell s offset + BitVec.ofNat 64 i = cell s (offset + i) := by
  rw [cell, cell, BitVec.add_assoc, BitVec.ofNat_add]

theorem cell_nat (fit : (slot s).Valid) {i : Nat} (bound : i < 136) :
    (cell s i).toNat = (s.reg 11).toNat + i := by
  change (s.reg 11).toNat + 136 ≤ 2^64 at fit
  rw [cell, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem cell_in (fit : (slot s).Valid) {i : Nat} (bound : i < 136) :
    (slot s).Contains (cell s i) :=
  region_contains_offset _ fit i bound

theorem part_contains (fit : (slot s).Valid) {i offset width : Nat}
    (start : offset < 136) (bound : i < 136) :
    (part s offset width).Contains (cell s i) ↔ offset ≤ i ∧ i < offset + width := by
  simp only [part, Region.Contains, cell_nat fit bound, cell_nat fit start]
  omega

theorem part_inside (fit : (slot s).Valid) {offset width : Nat} (bound : offset + width ≤ 135)
    {a : Addr} (hit : (part s offset width).Contains a) : (slot s).Contains a := by
  simp only [part, Region.Contains, cell_nat fit (show offset < 136 by omega)] at hit
  change (s.reg 11).toNat ≤ a.toNat ∧ a.toNat < (s.reg 11).toNat + 136
  omega

theorem FieldResult.untouched {first t : CPU} {field : Field}
    (result : FieldResult linked s first t field) (fit : (slot s).Valid)
    {i : Nat} (bound : i < 136) (miss : i < field.offset ∨ field.offset + field.width ≤ i) :
    t.mem.read8 (cell s i) = first.mem.read8 (cell s i) := by
  apply result.kept
  have b := field.bounds
  rw [show field.target s = part s field.offset field.width from rfl,
    part_contains fit (by omega) bound]
  omega

theorem FieldResult.spills {first t : CPU} {field : Field}
    (result : FieldResult linked s first t field) (entry : Entry layout ordinary p linked s initial)
    (saved : SavedFrame s first) : SavedFrame s t := by
  intro a hit
  have held := (stack_geometry entry.stackDepth entry.stackAligned).2.2.2 a hit
  exact (result.kept a (fun h =>
    (tail_frames entry).1 a held ((field.region entry.slotFits).2 a h))).trans (saved a hit)

theorem FieldResult.counter_kept {first t : CPU} {field : Field}
    (result : FieldResult linked s first t field) (entry : Entry layout ordinary p linked s initial) :
    t.mem.read64 (cpuRoot s + 144#64) = first.mem.read64 (cpuRoot s + 144#64) := by
  apply read64_of_bytes
  intro i
  have hit := region_contains_offset _ entry.counterFits i.val i.isLt
  exact result.kept _ (fun h => (tail_frames entry).2.2.1 _ ((field.region entry.slotFits).2 _ h) hit)

theorem spill_outside (entry : Entry layout ordinary p linked s initial)
    {a : Addr} (outside : ¬ (wholeStack s).Contains a) : (savedMemory s).read8 a = s.mem.read8 a := by
  apply saved_outside
  intro x member i eq
  exact outside (eq.symm ▸ (stack_geometry entry.stackDepth entry.stackAligned).2.2.2 _
    (spill_loan entry member i))

end Discv5.ChallengeNew.RISCV64
