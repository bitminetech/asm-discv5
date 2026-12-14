import ImportedProofs.Discv5ChallengeNew.RISCV64.StoreAdmission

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

open Discv5.Reseed.RISCV64 (projection_eager)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem store_continues (entry : Entry layout ordinary p linked s initial) :
    ∀ site ∈ Discv5.StoreBE.RISCV64.sites,
      sequenceBase linked + BitVec.ofNat 64 site.offset ≠ s.reg 1 := by
  have offsets : (Discv5.StoreBE.RISCV64.sites.map (·.offset)).all (· < 24) = true := by decide +kernel
  intro site member back
  have bound := List.all_eq_true.mp offsets _ (List.mem_map_of_mem member)
  apply entry.returnOutside
  rw [← back]
  exact loanAt (r := codeRegion (sequenceBase linked)) (by simp [codeLoans, sequenceBase])
    (store_layout linked).1 (i := site.offset) (of_decide_eq_true bound)

theorem store_system {last : RegisterMachine} (kept : Discv5.StoreBE.RISCV64.Kept m last) :
    SystemRegistersAgree m last := by
  intro r outside
  apply kept.protectedRegisters
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

structure StoreResult (linked : LinkedImage) (s current t : CPU) : Prop where
  pc : t.pc = wrappedAddress linked + 188#64
  sp : t.reg 2 = frame s
  bytes : BytesAt t.mem (s.reg 11 + 127#64) (Discv5.StoreBE.ethlibEncode (knownSequence (cpuInput s)) 8)
  kept : ∀ a, ¬ (sequenceRegion s).Contains a → t.mem.read8 a = current.mem.read8 a
  resources : StageResources linked s t

theorem store_result {last : RegisterMachine} {events}
    (entry : Entry layout ordinary p linked s initial)
    (platform : StorePlatform layout ordinary linked s initial store)
    (before : CallerState layout ordinary linked s initial m current)
    (args : SequenceArgs linked s current (s.reg 11 + 127#64))
    (grant : StoreGrant layout store (sequenceBase linked) m)
    (call : Discv5.StoreBE.RISCV64.Call (sequenceBase linked) m last events) :
    StoreResult linked s current (afterLookup layout last current) ∧
    SystemRegistersAgree m last ∧ RAMFrame ordinary m last := by
  obtain ⟨kept, sp, pc⟩ := _root_.RISCV64.discv5_store_be.equal.abi _ _ _ _ _ grant.entry call
  obtain ⟨result, other, frame⟩ := store_readback grant before.native call
  have bytes : BytesAt (afterLookup layout last current).mem (current.reg 10)
      (Discv5.StoreBE.ethlibEncode (current.reg 11) (current.reg 12).toNat) := by
    intro i hi
    rw [getElem!_pos _ i hi]
    exact result ⟨i, by simpa using hi⟩
  rw [args.dst, args.value, args.width] at bytes
  rw [args.dst, args.width] at other
  rw [(store_arguments before.native).2.2.2, args.link, (store_layout linked).2.2.2.2] at pc
  obtain ⟨fit, inside⟩ := sequence_region entry.slotFits
  have untouched (a : Addr) (outside : ¬ (sequenceRegion s).Contains a) :
      (afterLookup layout last current).mem.read8 a = current.mem.read8 a := by
    apply other
    intro i hi hit
    exact outside (hit.symm ▸ region_contains_offset _ fit i hi)
  refine ⟨⟨afterLookup_pc pc, (afterLookup_stack before.native sp rfl).trans args.sp, ?_, untouched,
    ⟨fun a => (before.resources.permits a).trans (afterLookup_permissions a),
      before.resources.eager.trans (projection_eager _ _ _), ?_⟩⟩, store_system kept, platform.backing.symm ▸ frame⟩
  · exact bytes
  · intro a loan
    apply Eq.trans _ (before.resources.readOnly _ loan)
    exact untouched a (fun written =>
      entry.separated a ⟨slot s, by simp [writeLoans], inside a written⟩ loan)

end Discv5.ChallengeNew.RISCV64
