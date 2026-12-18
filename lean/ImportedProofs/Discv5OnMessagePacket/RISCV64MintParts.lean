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

open Discv5.Reseed.RISCV64 (applyHistory_regs)

theorem view_fixed {n : RegisterMachine}
    (before : VirtualState layout m current) (after : VirtualState layout n t)
    (g : n.regs.get? .x3 = m.regs.get? .x3) (tp : n.regs.get? .x4 = m.regs.get? .x4) :
    FixedPointers current t := by
  constructor
  · have a : (n.regs.get? .x3).map id = some (t.reg 3) := after.regs.gprs 3
    rw [g] at a
    exact Option.some.inj (a.symm.trans (before.regs.gprs 3))
  · have a : (n.regs.get? .x4).map id = some (t.reg 4) := after.regs.gprs 4
    rw [tp] at a
    exact Option.some.inj (a.symm.trans (before.regs.gprs 4))

theorem CopyRun.pointers {field last}
    (run : CopyRun plan start copy linked s initial m current field last out code) :
    FixedPointers current (copyResult layout current last) := by
  have keep := (_root_.RISCV64.discv5_copy.equal.abi _ _ _ _ _ run.grant.entry run.call).1
  apply view_fixed run.inputView run.state.native
  · rw [run.peers,applyHistory_regs]
    exact keep.protectedRegisters .x3 rfl
  · rw [run.peers,applyHistory_regs]
    exact keep.protectedRegisters .x4 rfl

theorem StoreRun.pointers {last es}
    (before : VirtualState layout m current)
    (run : StoreRun plan start store linked s initial m current last out es code) :
    FixedPointers current (afterLookup layout last current) := by
  have keep := (_root_.RISCV64.discv5_store_be.equal.abi _ _ _ _ _ run.grant.entry run.call).1
  apply view_fixed before run.state.native
  · rw [run.peers,applyHistory_regs]
    exact keep.protectedRegisters .x3 rfl
  · rw [run.peers,applyHistory_regs]
    exact keep.protectedRegisters .x4 rfl

theorem SearchRun.pointers {child last}
    (run : SearchRun plan start p linked s initial m current child last out code t) :
    FixedPointers (beforeSearch linked current) t := by
  obtain ⟨n,eq,path,_⟩ := run.result.serial
  have keep := (_root_.RISCV64.discv5_node_find.equal.abi _ _ _ _ _ run.admitted.entry path).2.2.2
  apply view_fixed run.inputs.native run.result.native
  · rw [eq,applyHistory_regs]
    exact keep.registers .x3 rfl
  · rw [eq,applyHistory_regs]
    exact keep.registers .x4 rfl

end Discv5.ChallengeNew.RISCV64
