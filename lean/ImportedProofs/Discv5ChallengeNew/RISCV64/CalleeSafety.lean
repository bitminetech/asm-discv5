import ImportedProofs.Discv5ChallengeNew.RISCV64.WrapperLoans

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

open Discv5.RISCV64.LinuxRAM (Span)

structure CopySafe (copy : CopyMap) (linked : LinkedImage) (s : CPU) (field : Field)
    (events : List Discv5.Copy.RISCV64.Access) : Prop where
  fetched : ∀ e ∈ events, ∀ g ∈ e.granules, Span (codeRegion (fieldBase linked)) g.1 g.2 ∧
    ∀ i < g.2, copy.executable (g.1 + BitVec.ofNat 64 i)
  reads : ∀ a ∈ events.filterMap Discv5.Copy.RISCV64.Access.read,
    (field.source linked s).Contains a ∧ InLoans (readLoans linked s) a ∧ copy.readable a
  writes : ∀ a ∈ events.filterMap Discv5.Copy.RISCV64.Access.write,
    (field.target s).Contains a ∧ (slot s).Contains a ∧ copy.writable a

theorem CopyRun.safe {field : Field} {last : RegisterMachine}
    (entry : Entry layout ordinary p linked s initial)
    (r : CopyRun plan start copy linked s initial m current field last out code) :
    CopySafe copy linked s field (field.events linked s) := by
  obtain ⟨fetch, reads, writes, _⟩ :=
    _root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ r.grant.entry r.call
  obtain ⟨src, dst⟩ := copy_regions r.inputView r.args
  rw [src] at reads
  rw [dst] at writes
  exact ⟨fetch, fun a h => ⟨(reads a h).1, field.read linked s (reads a h).1, (reads a h).2⟩,
    fun a h => ⟨(writes a h).1, (field.region entry.slotFits).2 a (writes a h).1, (writes a h).2⟩⟩

structure StoreSafe (store : Discv5.StoreBE.RISCV64.Placement) (linked : LinkedImage) (s : CPU)
    (events : List Discv5.StoreBE.RISCV64.Access) : Prop where
  fetched : ∀ e ∈ events, ∀ g ∈ e.granules,
    Span (Discv5.StoreBE.RISCV64.codeRegion (sequenceBase linked)) g.1 g.2 ∧
    ∀ i < g.2, store.executable (g.1 + BitVec.ofNat 64 i)
  writes : ∀ a ∈ events.filterMap Discv5.StoreBE.RISCV64.Access.write,
    (sequenceRegion s).Contains a ∧ (slot s).Contains a ∧ store.writable a

theorem Recording.store_safe (entry : Entry layout ordinary p linked s initial)
    (r : Recording plan p copy store linked s initial out code t) :
    StoreSafe store linked s r.observation.encode := by
  obtain ⟨fetch, writes, _⟩ := _root_.RISCV64.discv5_store_be.equal.memorySafety _ _ _ _ _
    r.encode.grant.entry r.encode.call
  rw [store_output r.search.state.native r.search.store] at writes
  exact ⟨fetch, fun a h => ⟨(writes a h).1, (sequence_region entry.slotFits).2 a (writes a h).1,
    (writes a h).2⟩⟩

structure ScanSafe (p : Placement) (linked : LinkedImage) (s : CPU) (child : RegisterMachine)
    (events : List Discv5.NodeFind.RISCV64.Access) : Prop where
  granted : ∀ e ∈ events, Granted p child (lookupBase linked) e
  limited : ∀ a, Protected p child (lookupBase linked) a → protectedAddress linked s a
  stackOnly : ∀ a, (stack child).Contains a → (wholeStack s).Contains a

theorem Recording.scan_safe (entry : Entry layout ordinary p linked s initial)
    (r : Recording plan p copy store linked s initial out code t) :
    ScanSafe p linked s r.findChild r.observation.scan := by
  obtain ⟨last, _, serial, _⟩ := r.search.result.serial
  have granted := (_root_.RISCV64.discv5_node_find.equal.memorySafety _ _ _ _ _
    r.search.admitted.entry serial).1
  have inputs := lookup_inputs entry r.search.inputs.native r.search.inputs.resources r.search.args
  have root := find_state_pointer entry r.search.inputs.native r.search.inputs.resources inputs.ctx
  have frameBound := find_stack_from_caller entry.stackDepth inputs.stack
  exact ⟨granted, fun _ => find_protected_from_caller inputs.ctx inputs.needleAt root frameBound, frameBound⟩

end Discv5.ChallengeNew.RISCV64
