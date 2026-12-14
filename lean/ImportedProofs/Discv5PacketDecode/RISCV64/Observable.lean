import ImportedProofs.Discv5PacketDecode.RISCV64.ScriptBound
import ImportedProofs.Discv5PacketDecode.RISCV64.Access
import ImportedProofs.Discv5PacketDecode.RISCV64.NativeOutput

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

structure SamePublic (a b : CPU) : Prop where
  locations : places a = places b
  returnAddress : a.reg 1 = b.reg 1

def Observed (plan : Timeline layout ordinary) (linked : LinkedImage) (initial : CPU)
    (packet : ByteList) (start : RegisterMachine) (ops : List instruction) (final : RegisterMachine)
    (trace : Script) : Prop :=
  (∃ t, Run plan linked initial packet 0 start initial trace ops.length final t) ∧
    ops.length = cost trace

theorem FullRun.observed (full : FullRun plan linked initial packet node start ops final trace t) :
    Observed plan linked initial packet start ops final trace :=
  ⟨⟨_, full.recording⟩, full.length⟩

theorem Result.status {spec : Option Header}
    (out : Result layout initial final spec) :
    readGpr final 10 = some (if spec.isSome then 0#64 else 6#64) := by
  cases spec with
  | none => exact out
  | some value => exact out.1

theorem common_trace {other : CPU} {n : RegisterMachine} {right : Timeline layout ordinary}
    (ctx : Context layout ordinary placement linked initial packet node start)
    (ctx' : Context layout ordinary placement linked other packet node n)
    (same : SamePublic initial other)
    (a : CompletedCall plan initial start ops final)
    (b : CompletedCall right other n more last) :
    ∃ trace, Observed plan linked initial packet start ops final trace ∧
      Observed right linked other packet n more last trace ∧ ops.length = more.length := by
  obtain ⟨_, _, l⟩ := a.recovers ctx
  obtain ⟨_, _, r⟩ := b.recovers ctx'
  have eq := l.expected.trans ((congrArg (fun loc => script linked loc packet node)
    same.locations).trans r.expected.symm)
  exact ⟨_, l.observed, eq.symm ▸ r.observed, l.length.trans ((congrArg cost eq).trans r.length.symm)⟩

theorem separated (ctx : Context layout ordinary placement linked initial packet node start)
    (write : PeerWrite layout ordinary) (a : Addr)
    (borrowed : (scope linked initial packet.size).protected a) :
    layout.backing a ≠ write.physical :=
  write.apart a ((ctx.env.observed a).mpr borrowed)

end Discv5.PacketDecode.RISCV64
