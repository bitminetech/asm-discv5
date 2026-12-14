import ImportedProofs.Discv5PacketDecode.RISCV64.CopyRanges
import ImportedProofs.Discv5PacketDecode.RISCV64.CipherSegment

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sameExec TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  ScheduledCopyPath ObservationGranted NativeEffects applyPeer fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.MessageDecrypt.RISCV64 (CopyResult)
open Crypto.ARM64.Imported (caller_region_read)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

open Crypto.AES128CTR.RISCV64 hiding constantRegion literalAddress Op
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)
open EthLibPacket.Cryptography.Aes (Block)
open Discv5.MessageDecrypt.RISCV64 (restoreRights noLogicalOutsideWrite)
open Crypto.Baseline (CallAccess)
open LeanRV64D
variable {iv : Block} {t : CPU}

open Discv5.ChallengeNew.RISCV64 (NativePrefix ScopedPrefix peer_native_effects history_footprint)

variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}


theorem Deployment.store (env : Deployment layout ordinary placement linked initial packet start)
    {addr : Addr} {width : Nat} (span : layout.StoreSpan addr (layout.backing addr) width)
    (i : Nat) (h : i < width) :
    (scope linked initial packet.size).exclusive (addr + BitVec.ofNat 64 i) := by
  obtain ⟨q, owned, mapped⟩ := env.writable _ (span.ownedBytes i h)
  have same := span.exclusive i h q ((env.observed q).mpr (.inr owned)) mapped
  exact same ▸ owned

theorem Deployment.access (env : Deployment layout ordinary placement linked initial packet start)
    {a : Access} {width : Nat} (grant : ObservationGranted layout m s width a) :
    CallAccess (scope linked initial packet.size) (memoryEvent a) := by
  refine ⟨?_, ?_, fun _ => id, fun _ => id⟩
  · intro p hit
    cases a with
    | fetch addr bytes =>
      obtain ⟨i, h, rfl⟩ := hit
      exact (env.observed _).mp (grant.2.observedBytes i h)
    | read addr w =>
      obtain ⟨i, h, rfl⟩ := hit
      exact (env.observed _).mp (grant.2.observedBytes i h)
    | write => exact False.elim hit
  · intro p hit
    cases a with
    | fetch | read => exact False.elim hit
    | write addr w =>
      obtain ⟨i, h, rfl⟩ := hit
      exact env.store grant.2.2 i h

theorem Deployment.local_safe (env : Deployment layout ordinary placement linked initial packet start)
    {obs : List Access}
    (run : ScheduledLocal layout ordinary linked (linkedAddress linked) m peers sites' obs final) :
    ∀ a ∈ obs, CallAccess (scope linked initial packet.size) (memoryEvent a) := by
  induction run with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons _ _ _ _ grants _ _ _ _ ih =>
    intro a h
    rcases List.mem_append.mp h with here | later
    · exact env.access (grants a here)
    · exact ih a later

theorem ctr_safe (entry : Entry linked initial packet node)
    {child : CPU} (regs : CtrRegisters initial child)
    {a : Access} (grant : CallAccess (ctrLoan linked child) (memoryEvent a)) :
    CallAccess (scope linked initial packet.size) (memoryEvent a) := by
  obtain ⟨protectedAddr, write, _⟩ := ctr_loan_parent entry regs
  exact ⟨fun p h => protectedAddr p (grant.1 p h), fun p h => write p (grant.2.1 p h), grant.2.2⟩

end Discv5.PacketDecode.RISCV64
