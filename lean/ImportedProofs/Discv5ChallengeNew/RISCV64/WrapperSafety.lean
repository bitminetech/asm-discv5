import ImportedProofs.Discv5ChallengeNew.RISCV64.PublicTrace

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

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Random.RISCV64 (entered entry_registers outputRegion wrapperRegion shaAddress)
open Discv5.MessageDecrypt.RISCV64 (childView restoreRights)

variable {store : Discv5.StoreBE.RISCV64.Placement} {plan : Timeline layout ordinary}
  {start : Nat} {code : List instruction} {out : RegisterMachine} {t : CPU}


variable {plan' : Timeline layout ordinary} {initial' out' : RegisterMachine}
  {final final' : CPU} {code' : List instruction}
open Discv5.Reseed.RISCV64 (saveLocations fetchGranules)

def WrapperAccess (linked : LinkedImage) (s : CPU) : Crypto.RISCV64.Access → Prop
  | .fetch a n => ∀ j < n, InLoans (codeLoans linked) (a + BitVec.ofNat 64 j)
  | .read a w => ∀ j < w.bytes, InLoans (readLoans linked s ++ [wholeStack s]) (a + BitVec.ofNat 64 j)
  | .write a w => ∀ j < w.bytes, InLoans (writeLoans s) (a + BitVec.ofNat 64 j)

theorem wrapper_fetch {offset : Nat} (linked : LinkedImage) (inside : offset + 4 ≤ 220) :
    ∀ width, width ≤ 4 → WrapperAccess linked s
      (.fetch (wrappedAddress linked + BitVec.ofNat 64 offset) width) := by
  intro width fit j hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact loanAt (r := ⟨wrappedAddress linked, 220⟩) (by simp [codeLoans]) (code_geometry linked).1
    (i := offset + j) (by change offset + j < 220; omega)

theorem wrapper_sites (linked : LinkedImage) (s : CPU) :
    ∀ site ∈ Discv5.ChallengeNew.RISCV64.sites, ∀ a ∈
      fetchGranules (wrappedAddress linked + BitVec.ofNat 64 site.offset) site.encoding.width,
      WrapperAccess linked s a := by
  intro site member a h
  have bound := (word_in_linked_image member).2.1
  rw [image_length] at bound
  unfold fetchGranules at h
  split at h
  · rw [List.mem_singleton] at h
    subst a
    exact wrapper_fetch linked (by omega) _ (by decide)
  · split at h
    · rw [List.mem_singleton] at h
      subst a
      exact wrapper_fetch linked (by omega) _ (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact wrapper_fetch linked (by omega) _ (by decide)
      · intro j hi
        rw [BitVec.add_assoc, BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact loanAt (r := ⟨wrappedAddress linked, 220⟩) (by simp [codeLoans]) (code_geometry linked).1
          (i := site.offset + (2 + j)) (by change _ < 220; omega)

theorem safe_prologue (entry : Entry layout ordinary p linked s initial) :
    ∀ a ∈ localData prologueBlock s, WrapperAccess linked s a := by
  rw [localData, prologue_accesses]
  intro a member
  rcases List.mem_append.mp member with spill | load
  · obtain ⟨x, seen, rfl⟩ := List.mem_map.mp spill
    intro i hi
    have cell := spill_loan entry seen ⟨i, hi⟩
    exact ⟨wholeStack s, by simp [writeLoans], (stack_geometry entry.stackDepth entry.stackAligned).2.2.2 _ cell⟩
  · rcases List.mem_singleton.mp load with rfl
    intro i hi
    exact loanAt (r := rootLoan s) (by simp [readLoans, dataLoans])
      (entry.inputFits _ (by simp [dataLoans])) hi

theorem safe_restore (entry : Entry layout ordinary p linked s initial)
    (sp : current.reg 2 = frame s) :
    ∀ a ∈ localData restoreBlock current, WrapperAccess linked s a := by
  have loads : localData restoreBlock current = saveLocations.map
      (fun x => Crypto.RISCV64.Access.read (frame s + BitVec.ofNat 64 x.2) .double) := by
    rw [localData, restore_accesses, sp]
    rfl
  rw [loads]
  intro a member
  obtain ⟨x, seen, rfl⟩ := List.mem_map.mp member
  intro i hi
  exact ⟨wholeStack s, by simp, (stack_geometry entry.stackDepth entry.stackAligned).2.2.2 _
    (spill_loan entry seen ⟨i, hi⟩)⟩

theorem safe_clock (entry : Entry layout ordinary p linked s initial) (locals : Locals s current) :
    ∀ a ∈ localData clockBlock current, WrapperAccess linked s a := by
  rw [localData, clock_accesses, locals.ctx, locals.dst]
  intro a h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · intro i hi
    exact loanAt (r := clockLoan s) (by simp [readLoans, dataLoans])
      (entry.inputFits _ (by simp [dataLoans])) hi
  · intro i hi
    change i < 8 at hi
    change InLoans _ (cell s 64 + BitVec.ofNat 64 i)
    rw [cell_at]
    exact cell_granted entry (by omega)

end Discv5.ChallengeNew.RISCV64
