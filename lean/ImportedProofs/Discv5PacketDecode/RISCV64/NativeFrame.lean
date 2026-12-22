import ImportedProofs.Discv5PacketDecode.RISCV64.NativeRun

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

variable {trace : List Observation} {more : List instruction} {u : CPU}

def changeable (plan : Timeline layout ordinary) (n : Nat) (a : Addr) : Prop :=
  layout.owned a ∨ ∃ peer, some peer ∈ ticks plan 0 n ∧ peer.physical = a

theorem FullRun.frame (full : FullRun plan linked initial packet node start ops final trace t) :
    RAMFrame (changeable plan ops.length) start final :=
  full.segment.steps.writes _ (fun _ h => .inl h) (fun peer member => .inr ⟨peer, member, rfl⟩)

theorem FullRun.serial (full : FullRun (layout := layout) (ordinary := ordinary)
    (fun _ => none) linked initial packet node start ops final trace t) :
    RAMFrame layout.owned start final := by
  apply full.segment.steps.writes _ (fun _ h => h)
  intro peer member
  generalize ops.length = n at member
  suffices absent : ∀ i, some peer ∉ ticks (fun _ => none) i n from False.elim (absent 0 member)
  clear member
  induction n with
  | zero => simp [ticks]
  | succ n ih => simp [ticks, ih]

def SharedPreserved (layout : TranslatedMemory) (linked : LinkedImage) (initial : CPU)
    (packet : ByteList) (start final : RegisterMachine) : Prop :=
  ∀ a, (scope linked initial packet.size).shared a →
    final.mem[(layout.backing a).toNat]? = start.mem[(layout.backing a).toNat]?

theorem FullRun.shared (ctx : Context layout ordinary placement linked initial packet node start)
    (full : FullRun plan linked initial packet node start ops final trace t) :
    SharedPreserved layout linked initial packet start final := by
  intro a shared
  have visible := (ctx.env.observed a).mpr (.inl shared)
  apply full.frame.outside
  rintro (owned | ⟨peer, _, same⟩)
  · obtain ⟨q, writable, mapped⟩ := ctx.env.writable _ owned
    have equal := ctx.env.unique _ writable a visible mapped.symm
    exact ctx.entry.exclusive q writable (equal ▸ shared)
  · exact peer.apart a visible same.symm

end Discv5.PacketDecode.RISCV64
