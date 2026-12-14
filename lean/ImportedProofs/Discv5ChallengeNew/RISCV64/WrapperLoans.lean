import ImportedProofs.Discv5ChallengeNew.RISCV64.WrapperSafety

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
open Discv5.Reseed.RISCV64 (fetchGranules)

theorem safe_byte (entry : Entry layout ordinary p linked s initial)
    {i : Nat} (bound : i < 136) : WrapperAccess linked s (.write (cell s i) .byte) := by
  intro j hj
  change j < 1 at hj
  rw [cell_at]
  exact cell_granted entry (by omega)

theorem safe_fixed (entry : Entry layout ordinary p linked s initial)
    (cursor : current.reg 10 = cell s 94) :
    ∀ a ∈ localData nonceBlock current, WrapperAccess linked s a := by
  rw [localData, nonce_accesses, cursor]
  intro a h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [show cell s 94 + 0 = cell s 94 from cell_at s 94 0]
    exact safe_byte entry (by decide)
  · rw [show cell s 94 + 1 = cell s 95 from cell_at s 94 1]
    exact safe_byte entry (by decide)
  · rw [show cell s 94 + 2 = cell s 96 from cell_at s 94 2]
    exact safe_byte entry (by decide)

theorem safe_size (entry : Entry layout ordinary p linked s initial)
    (cursor : current.reg 10 = cell s 109) :
    ∀ a ∈ localData idNonceBlock current, WrapperAccess linked s a := by
  rw [localData, idNonce_accesses, cursor]
  intro a h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [show cell s 109 + 0 = cell s 109 from cell_at s 109 0]
    exact safe_byte entry (by decide)
  · rw [show cell s 109 + 1 = cell s 110 from cell_at s 109 1]
    exact safe_byte entry (by decide)

theorem safe_test (entry : Entry layout ordinary p linked s initial)
    (pc : current.pc = wrappedAddress linked + 172#64)
    (result : current.reg 10 = ((selected s).map (cpuNode s)).getD 0#64) :
    ∀ a ∈ lookupAccess current, WrapperAccess linked s a := by
  intro a h
  unfold lookupAccess at h
  rcases List.mem_append.mp h with branch | next
  · rw [pc] at branch
    exact wrapper_sites linked s lookupBranch (List.getElem_mem (l := sites) (n := 58) _) a branch
  split at next
  · cases next
  next nonzero =>
    rcases List.mem_append.mp next with load | data
    · have fall : (branchInstruction.step current).pc = wrappedAddress linked + 174#64 := by
        change (if Branch.taken .eq (current.reg 10) (current.reg 0) then
          current.advance 4 else current.advance 2).pc = _
        rw [show current.reg 0 = 0 from reg_zero current]
        simp [Branch.taken, show current.reg 10#5 ≠ 0#64 from nonzero, CPU.advance, pc, BitVec.add_assoc]
      rw [fall] at load
      exact wrapper_sites linked s lookupLoad (List.getElem_mem (l := sites) (n := 59) _) a load
    · rcases List.mem_singleton.mp data with rfl
      intro i hi
      rw [result]
      cases eq : selected s with
      | none => exact False.elim (nonzero (result.trans (by rw [eq]; rfl)))
      | some j =>
        obtain ⟨r, member, within⟩ := sequence_loan entry (selected_bound s eq) (j := i) hi
        exact ⟨r, List.mem_append_left _ member, within⟩

structure WrapperSafe (linked : LinkedImage) (s : CPU) (tr : Observation) : Prop where
  fetches : ∀ site ∈ Discv5.ChallengeNew.RISCV64.sites, ∀ a ∈
      fetchGranules (wrappedAddress linked + BitVec.ofNat 64 site.offset) site.encoding.width,
      WrapperAccess linked s a
  prologue : ∀ a ∈ tr.save, WrapperAccess linked s a
  clock : ∀ a ∈ tr.clock, WrapperAccess linked s a
  fixed : ∀ a ∈ tr.fixed, WrapperAccess linked s a
  size : ∀ a ∈ tr.size, WrapperAccess linked s a
  selection : ∀ a ∈ tr.selection, WrapperAccess linked s a
  restore : ∀ a ∈ tr.restore, WrapperAccess linked s a
  registerOnly : ∀ v : CPU, localData endpointBlock v = [] ∧
    localData protocolDestinationBlock v = [] ∧ localData protocolSourceBlock v = [] ∧
    localData findBlock v = [] ∧ localData sequenceBlock v = []

theorem Recording.wrapper_safe (entry : Entry layout ordinary p linked s initial)
    (r : Recording plan p copy store linked s initial out code final) : WrapperSafe linked s r.observation := by
  refine ⟨wrapper_sites linked s, safe_prologue entry, safe_clock entry r.identity.locals,
    safe_fixed entry r.protocol.post.cursor, safe_size entry r.header.cursor,
    safe_test entry r.search.result.pc r.search.result.result, safe_restore entry r.encode.post.sp, ?_⟩
  intro v
  simp only [localData, endpoint_accesses, protocolDestination_accesses, protocolSource_accesses,
    find_accesses, sequence_accesses, and_self]

end Discv5.ChallengeNew.RISCV64
