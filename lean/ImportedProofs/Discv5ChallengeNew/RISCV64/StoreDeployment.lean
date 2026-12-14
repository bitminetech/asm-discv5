import ImportedProofs.Discv5ChallengeNew.RISCV64.SearchRun
import ImportedProofs.Discv5ChallengeNew.RISCV64.CallGrants
import ImportedProofs.Discv5ChallengeNew.RISCV64.LeafPrefix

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

open Discv5.StoreBE.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "StoreMap" => Discv5.StoreBE.RISCV64.Placement
variable {store : StoreMap}

def sequenceRegion (s : CPU) : Region := ⟨s.reg 11 + 127#64, 8⟩
def sequenceBase (linked : LinkedImage) := storeBase (wrappedAddress linked)

structure StorePlatform (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (s : CPU) (initial : RegisterMachine) (store : StoreMap) : Prop where
  mapping : ∀ a, store.physical a = layout.backing a
  backing : ordinary = store.ordinary
  executable : store.executable (resumePC linked 7)
  ram : ∀ m, SystemRegistersAgree initial m → RAMFrame ordinary initial m →
    LinuxBoundary store m (codeRegion (sequenceBase linked)) (sequenceRegion s)

def StoreImage (linked : LinkedImage) (s : CPU) : Prop :=
  ∀ i : Fin Discv5.StoreBE.RISCV64.imageBytes.length,
    s.mem.read8 (sequenceBase linked + BitVec.ofNat 64 i.val) = Discv5.StoreBE.RISCV64.imageBytes[i.val]

theorem store_layout (linked : LinkedImage) :
    (codeRegion (sequenceBase linked)).Valid ∧ (sequenceBase linked).toNat % 4 = 0 ∧
    Sail.BitVec.access (resumePC linked 7) 0 = 0#1 ∧
    (sequenceBase linked).toNat + 24 ≤ (resumePC linked 7).toNat ∧
    resumePC linked 7 = wrappedAddress linked + 188#64 := by
  unfold Region.Valid
  cases linked <;> decide +kernel

theorem sequence_region (fit : (slot s).Valid) :
    (sequenceRegion s).Valid ∧ ∀ a, (sequenceRegion s).Contains a → (slot s).Contains a := by
  change (s.reg 11).toNat + 136 ≤ 2^64 at fit
  have base : (s.reg 11 + 127#64).toNat = (s.reg 11).toNat + 127 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · change (s.reg 11).toNat + 127 < 2^64
      omega
  simp only [sequenceRegion, slot, Region.Valid, Region.Contains, base]
  constructor
  · omega
  · intro a h
    omega

theorem store_loan (linked : LinkedImage) (s : CPU) {a : Addr}
    (belongs : (codeRegion (sequenceBase linked)).Contains a) : InLoans (readLoans linked s) a :=
  ⟨_, by simp [readLoans, sequenceBase, codeLoans], belongs⟩

theorem store_loaded (entry : Entry layout ordinary p linked s initial)
    (platform : StorePlatform layout ordinary linked s initial store) (image : StoreImage linked s)
    (before : CallerState layout ordinary linked s initial m current) :
    CodeLoaded store (sequenceBase linked) m := by
  intro i
  have listed : codeRegion (sequenceBase linked) ∈ readLoans linked s := by
    simp [readLoans, sequenceBase, codeLoans]
  have loan := loanAt listed (store_layout linked).1 (i := i.val) (by exact i.isLt)
  obtain ⟨region, member, hit⟩ := loan
  have seen := entry.observes _ ⟨region, List.mem_append_left _ member, hit⟩
  unfold virtualMemory
  rw [platform.mapping]
  exact (before.native.ram _ seen).trans ((before.resources.readOnly _ ⟨region, member, hit⟩).trans (image i))

end Discv5.ChallengeNew.RISCV64
