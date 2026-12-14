import ImportedProofs.Discv5ChallengeNew.RISCV64.StoreRun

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

open Discv5.Reseed.RISCV64 (read64_of_bytes saveLocations)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

def SavedFrame (s t : CPU) : Prop :=
  ∀ a, (saveStack s).Contains a → t.mem.read8 a = (savedMemory s).read8 a

theorem SavedFrame.words (entry : Entry layout ordinary p linked s initial)
    (saved : SavedFrame s current) :
    ∀ x ∈ saveLocations, current.mem.read64 (frame s + BitVec.ofNat 64 x.2) = s.reg x.1 := by
  intro x member
  apply Eq.trans _ (saved_slot s x member)
  apply read64_of_bytes
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply saved
  apply region_contains_offset _ (stack_geometry entry.stackDepth entry.stackAligned).2.1
  have bound := (save_locations_fit x member).1
  change x.2 + i.val < 112
  omega

def returnCode := (restoreBlock.map (·.instr)) ++ [returnSite.instr]
def returnCPU (t : CPU) := (⟨.ret, 2⟩ : Instruction).step (run restoreOps t)

structure Restored (s t : CPU) : Prop where
  pc : (returnCPU t).pc = s.reg 1
  sp : (returnCPU t).reg 2 = s.reg 2
  registers : ∀ x ∈ saveLocations, (returnCPU t).reg x.1 = s.reg x.1
  memory : (returnCPU t).mem = t.mem

theorem return_run (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = wrappedAddress linked + 188#64) (sp : current.reg 2 = frame s)
    (saved : SavedFrame s current) (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out, ExecutionAt plan (s.reg 1) start m returnCode out ∧
      CallerState layout ordinary linked s initial out (returnCPU current) ∧
      Restored s current ∧ out.regs.get? .PC = some (s.reg 1) ∧ NativeEffects m out := by
  have path := suffix_replay entry before.resources sp pc
  dsimp only at path
  rw [execBlock, restore_instructions] at path
  have words := saved.words entry
  obtain ⟨stack, halt, memory⟩ := save_frame_retained sp words entry.returnEven
  obtain ⟨out, run, state, effects⟩ := before.blockAt entry path (before.resources.unchanged memory) plan start
  exact ⟨_, run, state, ⟨halt, stack, restore_registers sp words, memory⟩,
    state.native.regs.pc.trans (congrArg some halt), effects⟩

theorem tail_frames (entry : Entry layout ordinary p linked s initial) :
    (wholeStack s).Disjoint (slot s) ∧ (wholeStack s).Disjoint (counter s) ∧
    (slot s).Disjoint (counter s) ∧ (findFrame s).Disjoint (saveStack s) ∧
    (∀ a, (findFrame s).Contains a → (wholeStack s).Contains a) := by
  have ⟨first, second, third⟩ : (wholeStack s).Disjoint (slot s) ∧
      (wholeStack s).Disjoint (counter s) ∧ (slot s).Disjoint (counter s) := by
    simpa [writeLoans, List.pairwise_cons, and_assoc] using entry.writesSeparate
  have depth := entry.stackDepth
  have frameNat : (frame s).toNat = (s.reg 2).toNat - 112 := by
    unfold frame
    rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le]
    · rfl
    · change 112 ≤ (s.reg 2).toNat
      omega
  have low : (frame s - 112#64).toNat = (frame s).toNat - 112 := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · change 112 ≤ (frame s).toNat
      omega
  refine ⟨first, second, third, ?_, ?_⟩
  · simp only [Region.Disjoint, Region.Contains, findFrame, saveStack, low]
    intro a h other
    omega
  · simp only [Region.Contains, findFrame, wholeStack, low, frameNat]
    intro a h
    rw [BitVec.toNat_sub_of_le depth]
    change (s.reg 2).toNat - 800 ≤ a.toNat ∧ a.toNat < (s.reg 2).toNat - 800 + 800
    omega

end Discv5.ChallengeNew.RISCV64
