import Reference.Discv5PacketDecodeBounds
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

def ABI (start final : RegisterMachine) : Prop :=
  final.regs.get? .PC = readGpr start 1 ∧ readGpr final 2 = readGpr start 2 ∧
  (∀ r ∈ saveRegisters, readGpr final r = readGpr start r) ∧
  (∀ r, r = 3#5 ∨ r = 4#5 → readGpr final r = readGpr start r) ∧ SystemRegistersAgree start final

theorem FullRun.abi (ctx : Context layout ordinary placement linked initial packet node start)
    (full : FullRun plan linked initial packet node start ops final trace t) :
    ABI start final := by
  have before := ctx.env.view.regs.gprs
  have after := full.cursor.view.regs.gprs
  obtain ⟨_, sp, saved, _⟩ := full.result
  refine ⟨full.completed.returned.trans (before 1).symm, ?_, ?_, ?_, full.cursor.system⟩
  · rw [after, before, sp]
  · intro r h; rw [after, before, saved r h]
  · intro r h; rw [after, before, full.kept r h]

/-- The header is a view of all 1064 physical output bytes. On failure only
the status is disclosed and the caller discards the output. -/
def Result (layout : TranslatedMemory) (initial : CPU) (final : RegisterMachine)
    (spec : Option Header) : Prop :=
  match spec with
  | none => readGpr final 10 = some 6#64
  | some header => readGpr final 10 = some 0#64 ∧ header.Bounds ∧
    ∃ mem, HeaderEncoding mem (initial.reg 12) header ∧
      ∀ a, (headerBuffer initial).Contains a →
        final.mem[(layout.backing a).toNat]?.getD 0 = mem.read8 a

theorem FullRun.output (ctx : Context layout ordinary placement linked initial packet node start)
    (full : FullRun plan linked initial packet node start ops final trace t) :
    Result layout initial final (reference node packet.bytes) := by
  have result := full.result.2.2.2
  have reg := full.cursor.view.regs.gprs 10
  cases h : reference node packet.bytes with
  | none =>
    rw [h] at result
    exact reg.trans (congrArg some result)
  | some header =>
    rw [h] at result
    obtain ⟨status, encoding⟩ := result
    exact ⟨reg.trans (congrArg some status), reference_bounds h, t.mem, encoding,
      fun a hit => full.cursor.view.ram _ ((ctx.env.observed _).mpr (.inr (.inl hit)))⟩

end Discv5.PacketDecode.RISCV64
