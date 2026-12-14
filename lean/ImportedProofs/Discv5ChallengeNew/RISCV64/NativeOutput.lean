import ImportedProofs.Discv5ChallengeNew.RISCV64.NativeReference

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

open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
open Discv5.Reseed.RISCV64 (NativeABI saveLocations)

theorem native_output (entry : Entry layout ordinary p linked s initial)
    (state : VirtualState layout out t) (result : SlotResult s t) :
    functional p initial out ∧
    (view p out).byteAt (challenge initial + 135#64) = (view p initial).byteAt (challenge initial + 135#64) := by
  have slotPtr := (native_inputs entry.native entry.mapping).2.1
  have seen (i : Nat) (inside : i < 136) : layout.observed (cell s i) :=
    entry.observedWrite (cell_granted entry inside)
  have read (i : Nat) (inside : i < 136) :
      (view p out).byteAt (cell s i) = t.mem.read8 (cell s i) :=
    (native_inputs state entry.mapping).2.2 _ (seen i inside)
  constructor
  · unfold functional
    rw [native_reference entry]
    dsimp only
    rw [sentAddress, clearAddress, counterAddress, slotPtr, entry.rootEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact (read i.val (by omega)).trans (result.sender i)
    · intro i
      change (view p out).byteAt (cell s 32 + BitVec.ofNat 64 i.val) = _
      rw [cell_at]
      exact (read _ (by omega)).trans (result.endpoint i)
    · apply Eq.trans _ result.time
      apply mapped_word_eq state entry.mapping
      intro i hi
      change layout.observed (cell s 64 + BitVec.ofNat 64 i)
      rw [cell_at]
      exact seen _ (by omega)
    · intro i hi
      apply Eq.trans _ (result.packet i hi)
      change (view p out).byteAt (cell s 72 + BitVec.ofNat 64 i) = _
      rw [cell_at]
      have valid : (reference (cpuInput s)).clear.length = 63 := clearBytes_length _ _ _ _
      exact read _ (by omega)
    · apply Eq.trans _ result.count
      exact mapped_word_eq state entry.mapping _ (fun i hi => entry.observedWrite
        ⟨counter s, by simp [writeLoans], region_contains_offset _ entry.counterFits i hi⟩)
  · rw [slotPtr]
    exact ((read 135 (by decide)).trans result.padding).trans
      ((native_inputs entry.native entry.mapping).2.2 _ (seen 135 (by decide))).symm

theorem FullRun.abi (entry : Entry layout ordinary p linked s initial)
    (run : FullRun plan p copy store linked s initial out code t) :
    NativeABI initial out ∧ SystemRegistersAgree initial out := by
  have preserved : t.reg 2 = s.reg 2 ∧ ∀ x ∈ saveLocations, t.reg x.1 = s.reg x.1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, tail, _⟩ := run.trace
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, restored, rfl, _⟩ := tail.trace
    exact ⟨restored.sp, restored.registers⟩
  have before := entry.native.regs.gprs
  have after := run.state.native.regs.gprs
  refine ⟨⟨run.halt.trans (before 1).symm, ?_, ?_⟩, run.state.system⟩
  · rw [after, before, preserved.1]
  · intro slot member _
    rw [after, before, preserved.2 _ member]

def changeable (plan : Timeline layout ordinary) (n : Nat) (a : Addr) : Prop :=
  layout.owned a ∨ ∃ peer, some peer ∈ ticks plan 0 n ∧ peer.physical = a

theorem FullRun.frame (run : FullRun plan p copy store linked s initial out code t) :
    RAMFrame (changeable plan code.length) initial out :=
  run.execution.writes _ (fun _ h => .inl h) (fun peer member => .inr ⟨peer, member, rfl⟩)

theorem FullRun.serial (run : FullRun (layout := layout) (ordinary := ordinary)
    (fun _ => none) p copy store linked s initial out code t) :
    RAMFrame layout.owned initial out := by
  apply run.execution.writes _ (fun _ h => h)
  intro peer member
  generalize code.length = n at member
  suffices absent : ∀ i, some peer ∉ ticks (fun _ => none) i n from False.elim (absent 0 member)
  clear member
  induction n with
  | zero => simp [ticks]
  | succ n ih => simp [ticks, ih]

end Discv5.ChallengeNew.RISCV64
