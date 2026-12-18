import ImportedProofs.Discv5OnMessagePacket.RISCV64MintParts
import ImportedProofs.Discv5SendMessage.RISCV64Draw
import ImportedProofs.Discv5PacketEncode.RISCV64Platform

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

open Discv5.Random.RISCV64 (FixedPointers local_fixed)
open PacketEncode.RISCV64 (fixedRegs)

open Discv5.Random.RISCV64 (run_wrapper_fixed callerBacking)
open SendMessage.RISCV64 (fixed_physical)

/-- Match the native prefix of the stronger random-wrapper theorem to the
    actual scheduled draw, with the same peers and same entry state. -/
theorem DrawRun.pointers {draw events}
    (entry : Entry layout ordinary p linked s initial)
    (run : DrawRun plan start copy linked s initial m current draw out code events t) :
    FixedPointers current (restoreRights current t) := by
  let owns := callerBacking layout linked (drawChild linked s current)
  let history := (ticks plan start drawCost).map (Option.map (restrictPeer (owns := owns)))
  have cost : history.length = Discv5.Random.RISCV64.ticks linked (drawChild linked s current) := by
    unfold history
    rw [List.length_map,ticks_length,draw_budget run.args]
  have grant := run.grant.boundary.entry
  obtain ⟨n,u,_,_,_,project,_,_,_,segment,fixed⟩ := run_wrapper_fixed grant history cost
  obtain ⟨_,native⟩ := draw_prefix entry.returnOutside (copy_continues entry) segment
  have first := unrestricted_prefix (ws := ticks plan start drawCost) (owns := owns) native
  have second := run.execution.native
  rw [run.length] at second
  have same := (first.deterministic second).2
  obtain ⟨g,tp⟩ := fixed_physical grant.view project fixed
  rw [same] at g tp
  have input : VirtualState layout m current :=
    ⟨⟨grant.view.regs.pc,grant.view.regs.gprs⟩,fun a h => grant.view.ram a h⟩
  exact view_fixed input run.state.native g tp

end Discv5.ChallengeNew.RISCV64
