import ImportedProofs.Discv5ChallengeNew.RISCV64.Framing
import ImportedProofs.Discv5ChallengeNew.RISCV64.StoreSchedule

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite CopyPeerAuthority)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem copy_grant_from_caller {layout : TranslatedMemory} {ordinary} {p linked initial entered}
    {copy : Discv5.Copy.RISCV64.Placement} {m : RegisterMachine}
    (caller : Entry layout ordinary p linked initial entered)
    (copyMap : ∀ a, copy.physical a = layout.backing a)
    (callee : Discv5.Copy.RISCV64.Entry copy (copyBase (wrappedAddress linked)) m)
    (input : ∀ a, (Discv5.Copy.RISCV64.input m).Contains a → protectedAddress linked initial a)
    (output : ∀ a, (Discv5.Copy.RISCV64.output m).Contains a → InLoans (writeLoans initial) a) :
    CopyGrant layout copy (copyBase (wrappedAddress linked)) m := by
  have destination (i : Nat) (fit : i < (Discv5.Copy.RISCV64.output m).size) :
      InLoans (writeLoans initial) (Discv5.Copy.RISCV64.pointer m + BitVec.ofNat 64 i) :=
    output _ (region_contains_offset _ callee.outputFit i fit)
  refine ⟨callee, copyMap, ?_, ?_, ?_, ?_⟩
  · intro i fit
    exact caller.observes _ (input _ (region_contains_offset _ callee.inputFit i fit))
  · intro i fit
    obtain ⟨r, loan, cell⟩ := destination i fit
    exact caller.observes _ ⟨r, List.mem_append_right _ loan, cell⟩
  · intro i fit a obs same
    exact caller.unique _ (destination i fit) a obs same
  · rintro a ⟨i, fit, same⟩
    have mapped : a = layout.backing (Discv5.Copy.RISCV64.pointer m + BitVec.ofNat 64 i) :=
      BitVec.eq_of_toNat_eq (same.trans (congrArg BitVec.toNat (copyMap _)))
    exact mapped.symm ▸ caller.owned _ (destination i fit)

theorem copy_peer_from_caller {layout : TranslatedMemory} {ordinary} {p linked initial entered}
    {copy : Discv5.Copy.RISCV64.Placement} {m : RegisterMachine}
    (caller : Entry layout ordinary p linked initial entered)
    (grant : CopyGrant layout copy (copyBase (wrappedAddress linked)) m)
    (native : ∀ a, ordinary a → copy.ordinary a)
    (input : ∀ a, (Discv5.Copy.RISCV64.input m).Contains a → protectedAddress linked initial a)
    (peer : PeerWrite layout ordinary) :
    CopyPeerAuthority copy (copyBase (wrappedAddress linked)) m peer := by
  refine ⟨native _ peer.writable, ?_, ?_, fun hit => peer.outsideOwned (grant.owned _ hit)⟩
  · intro a cell
    rw [grant.mapped]
    apply peer.apart _ (caller.observes _ ?_)
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (by simp [codeLoans]))), cell⟩
  · intro a cell
    rw [grant.mapped]
    exact peer.apart _ (caller.observes _ (input a cell))

theorem store_grant_from_caller {layout : TranslatedMemory} {ordinary} {p linked initial entered}
    {store : Discv5.StoreBE.RISCV64.Placement} {m : RegisterMachine}
    (caller : Entry layout ordinary p linked initial entered)
    (storeMap : ∀ a, store.physical a = layout.backing a)
    (callee : Discv5.StoreBE.RISCV64.Entry store (storeBase (wrappedAddress linked)) m)
    (output : ∀ a, (Discv5.StoreBE.RISCV64.output m).Contains a → InLoans (writeLoans initial) a) :
    StoreGrant layout store (storeBase (wrappedAddress linked)) m := by
  have destination (i : Nat) (fit : i < (Discv5.StoreBE.RISCV64.output m).size) :
      InLoans (writeLoans initial) (Discv5.StoreBE.RISCV64.pointer m + BitVec.ofNat 64 i) :=
    output _ (region_contains_offset _ callee.outputFit i fit)
  refine ⟨callee, storeMap, ?_, ?_⟩
  · intro i fit
    obtain ⟨r, loan, cell⟩ := destination i fit
    exact caller.observes _ ⟨r, List.mem_append_right _ loan, cell⟩
  · intro i fit a obs same
    exact caller.unique _ (destination i fit) a obs same

theorem store_peer_from_caller {layout : TranslatedMemory} {ordinary} {p linked initial entered}
    {store : Discv5.StoreBE.RISCV64.Placement} {m : RegisterMachine}
    (caller : Entry layout ordinary p linked initial entered)
    (grant : StoreGrant layout store (storeBase (wrappedAddress linked)) m)
    (native : ∀ a, ordinary a → store.ordinary a)
    (output : ∀ a, (Discv5.StoreBE.RISCV64.output m).Contains a → InLoans (writeLoans initial) a)
    (peer : PeerWrite layout ordinary) :
    StorePeerAuthority store (storeBase (wrappedAddress linked)) m peer := by
  refine ⟨native _ peer.writable, ?_, ?_⟩
  · intro a cell
    rw [grant.mapped]
    apply peer.apart _ (caller.observes _ ?_)
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (by simp [codeLoans]))), cell⟩
  · rintro ⟨i, fit, hit⟩
    have mapped : peer.physical = layout.backing (Discv5.StoreBE.RISCV64.pointer m + BitVec.ofNat 64 i) :=
      BitVec.eq_of_toNat_eq (hit.trans (congrArg BitVec.toNat (grant.mapped _)))
    exact peer.outsideOwned (mapped.symm ▸ caller.owned _ (output _
      (region_contains_offset _ grant.entry.outputFit i fit)))

end Discv5.ChallengeNew.RISCV64
