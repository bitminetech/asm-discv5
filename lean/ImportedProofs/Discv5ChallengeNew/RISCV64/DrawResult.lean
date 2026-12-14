import ImportedProofs.Discv5ChallengeNew.RISCV64.DrawAdmission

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

open Discv5.Random.RISCV64 (WrapperEffect initialKey initialCounter remaining)
open Discv5.Reseed.RISCV64 (saveLocations read64_of_bytes)
variable {draw : Draw} {completed : CPU}

def drawCost := callSteps 40 + 178

theorem draw_budget (args : DrawArgs linked s current draw) :
    Discv5.Random.RISCV64.ticks linked (drawChild linked s current) = drawCost := by
  have expected : remaining (entered linked (drawChild linked s current)) = 16 := by
    unfold remaining
    have r : (entered linked (drawChild linked s current)).reg 19#5 = current.reg 12 :=
      (entry_registers linked (drawChild linked s current)).2.2.2.1
    rw [r]
    change (current.reg 12).toNat = _
    rw [args.width]
    rfl
  rw [Discv5.Random.RISCV64.ticks, expected, Discv5.Random.RISCV64.budget_block (by decide),
    show 16 - min 16 32 = 0 from rfl, Discv5.Random.RISCV64.budget_empty]
  cases linked <;> decide +kernel

theorem draw_locals (before : Locals s current)
    (effect : WrapperEffect linked (drawChild linked s current) completed) :
    Locals s (restoreRights current completed) ∧
      (restoreRights current completed).reg 18 = current.reg 18 := by
  refine ⟨⟨effect.stack.trans before.sp, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (effect.abi (9#5, 16) (by decide +kernel) (by decide)).trans before.dst
  · exact (effect.abi (19#5, 32) (by decide +kernel) (by decide)).trans before.root
  · exact (effect.abi (20#5, 40) (by decide +kernel) (by decide)).trans before.temp
  · exact (effect.abi (26#5, 88) (by decide +kernel) (by decide)).trans before.ctx
  · exact effect.abi (18#5, 24) (by decide +kernel) (by decide)

theorem draw_key (entry : Entry layout ordinary p linked s initial)
    (resources : StageResources linked s current) (args : DrawArgs linked s current draw) :
    initialKey (drawChild linked s current) = (cpuInput s).randomKey := by
  funext i
  change current.mem.read8 (current.reg 10 + BitVec.ofNat 64 (112 + i.val)) =
    s.mem.read8 (cpuRoot s + 112#64 + BitVec.ofNat 64 i.val)
  rw [args.state, BitVec.ofNat_add, ← BitVec.add_assoc]
  apply resources.readOnly
  exact loanAt (r := randomKey s) (by simp [readLoans, dataLoans])
    (entry.inputFits _ (by simp [dataLoans])) i.isLt

theorem draw_counter (args : DrawArgs linked s current draw)
    (effect : WrapperEffect linked (drawChild linked s current) completed) :
    (restoreRights current completed).mem.read64 (cpuRoot s + 144#64) =
      current.mem.read64 (cpuRoot s + 144#64) + 1#64 := by
  have result := effect.counter
  rw [← args.state]
  exact result.trans (random_one_counter current args.width)

theorem draw_result (entry : Entry layout ordinary p linked s initial)
    (resources : StageResources linked s current) (args : DrawArgs linked s current draw)
    (effect : WrapperEffect linked (drawChild linked s current) completed) :
    BytesAt (restoreRights current completed).mem (cell s draw.offset)
      (drawBytes (cpuInput s).randomKey (current.mem.read64 (cpuRoot s + 144#64))) := by
  intro i hi
  have bound : i < 16 := by simpa [drawBytes] using hi
  rw [drawBytes_get _ _ bound, ← draw_key entry resources args, ← args.dst, ← args.state]
  apply effect.output
  change i < (current.reg 12).toNat
  rw [args.width]
  exact bound

end Discv5.ChallengeNew.RISCV64
