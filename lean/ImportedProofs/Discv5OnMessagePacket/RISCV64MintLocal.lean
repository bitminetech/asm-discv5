import ImportedProofs.Discv5OnMessagePacket.RISCV64MintRun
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

private theorem entered_fixed (linked : LinkedImage) (j : Fin 8) (u : CPU) :
    FixedPointers u (enteredState linked j u) := by
  have same := (entered_arguments linked j u).2.2.1
  exact ⟨same 3 (by decide) (by decide),same 4 (by decide) (by decide)⟩

theorem enterSender_fixed (linked : LinkedImage) (u : CPU) :
    FixedPointers u (enterSender linked u) := by
  have block : FixedPointers u (execBlock prologueBlock u) :=
    local_fixed _ _ (by decide +kernel)
  exact block.trans (entered_fixed _ _ _)

theorem enterEndpoint_fixed (linked : LinkedImage) (u : CPU) :
    FixedPointers u (enterEndpoint linked u) := by
  have block : FixedPointers u (execBlock endpointBlock u) :=
    local_fixed _ _ (by decide +kernel)
  exact block.trans (entered_fixed _ _ _)

theorem clockNext_fixed (linked : LinkedImage) (u : CPU) :
    FixedPointers u (clockNext linked u) := by
  have block : FixedPointers u (execBlock clockBlock u) :=
    local_fixed _ _ (by decide +kernel)
  exact block.trans (entered_fixed _ _ _)

theorem nonceNext_fixed (linked : LinkedImage) (u : CPU) :
    FixedPointers u (nonceNext linked u) := by
  have block : FixedPointers u (execBlock nonceBlock u) :=
    local_fixed _ _ (by decide +kernel)
  exact block.trans (entered_fixed _ _ _)

theorem idNonceNext_fixed (linked : LinkedImage) (u : CPU) :
    FixedPointers u (idNonceNext linked u) := by
  have block : FixedPointers u (execBlock idNonceBlock u) :=
    local_fixed _ _ (by decide +kernel)
  exact block.trans (entered_fixed _ _ _)

theorem beforeSearch_fixed (linked : LinkedImage) (u : CPU) :
    FixedPointers u (beforeSearch linked u) := by
  have block : FixedPointers u (execBlock findBlock u) :=
    local_fixed _ _ (by decide +kernel)
  exact block.trans (entered_fixed _ _ _)

theorem protocol_fixed (linked : LinkedImage) (u : CPU) :
    FixedPointers u (protocolNext linked u) := by
  have head : FixedPointers u (execBlock protocolDestinationBlock u) :=
    local_fixed _ _ (by decide +kernel)
  have mid : FixedPointers (execBlock protocolDestinationBlock u) (relativeSource u) := by
    simp (config := {decide := true}) [FixedPointers,relativeSource,protocolUpper,reg_put,reg_advance]
  have tail : FixedPointers (relativeSource u) (protocolReady u) :=
    local_fixed _ _ (by decide +kernel)
  exact ((head.trans mid).trans tail).trans (entered_fixed _ _ _)

theorem beforeStore_fixed (linked : LinkedImage) (u : CPU) :
    FixedPointers u (beforeStore linked u) := by
  have lookup : FixedPointers u (lookupOut u) := by
    exact ⟨lookup_saves u 3 (by decide) (by decide),lookup_saves u 4 (by decide) (by decide)⟩
  have tail : FixedPointers (lookupOut u) (execBlock sequenceBlock (lookupOut u)) :=
    local_fixed _ _ (by decide +kernel)
  exact (lookup.trans tail).trans (entered_fixed _ _ _)

theorem return_fixed (u : CPU) : FixedPointers u (returnCPU u) :=
  by
    have all := local_fixed (restoreOps ++ [⟨.ret,2⟩]) u (by decide +kernel)
    rw [Reseed.RISCV64.run_append] at all
    exact all

end Discv5.ChallengeNew.RISCV64
