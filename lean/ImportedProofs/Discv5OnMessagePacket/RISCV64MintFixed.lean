import ImportedProofs.Discv5OnMessagePacket.RISCV64MintDraw
import ImportedProofs.Discv5OnMessagePacket.RISCV64MintLocal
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

theorem IdentityRun.pointers (run : IdentityRun plan start copy linked s initial out code t) :
    FixedPointers s t := by
  obtain ⟨_,_,_,_,_,_,_,_,sender,_,endpoint,_,eq⟩ := run.trace
  rw [eq]
  exact (((enterSender_fixed linked s).trans sender.pointers).trans
    (enterEndpoint_fixed linked _)).trans endpoint.pointers

theorem Recording.pointers (entry : Entry layout ordinary p linked s initial)
    (r : Recording plan p copy store linked s initial out code t) : FixedPointers s t := by
  have first : FixedPointers s r.u := by
    rw [r.frontResult]
    exact (r.identity.pointers.trans (clockNext_fixed linked _)).trans (r.iv.pointers entry)
  have header : FixedPointers r.u r.v := by
    rw [r.headResult]
    exact (((protocol_fixed linked r.u).trans r.protocol.pointers).trans
      (nonceNext_fixed linked _)).trans r.nonce.pointers
  have second : FixedPointers r.v r.w := by
    rw [r.bodyResult]
    exact (idNonceNext_fixed linked r.v).trans (r.draw.pointers entry)
  have lookup := ((beforeSearch_fixed linked r.w).trans r.search.pointers).trans
    (beforeStore_fixed linked _)
  have tail : FixedPointers r.w t := by
    apply Eq.mpr (congrArg (FixedPointers r.w) r.tailResult)
    exact (lookup.trans (r.encode.pointers r.search.state.native)).trans (return_fixed _)
  exact ((first.trans header).trans second).trans tail

theorem CompletedCall.fixed (ctx : Context layout ordinary p copy store linked s initial)
    (view : VirtualState layout initial s)
    (run : CompletedCall plan s initial out code) : fixedRegs out = fixedRegs initial := by
  obtain ⟨t,full⟩ := run.recovers ctx
  obtain ⟨r⟩ := full.record
  have same := SendMessage.RISCV64.fixed_physical view full.state.native (r.pointers ctx.entry)
  exact Prod.ext same.1 same.2

end Discv5.ChallengeNew.RISCV64
