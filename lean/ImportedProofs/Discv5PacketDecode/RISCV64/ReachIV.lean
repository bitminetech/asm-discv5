import ImportedProofs.Discv5PacketDecode.RISCV64.Reach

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

variable {log : Script}
variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}


theorem reach_iv (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280)
    (large : 16 ≤ packet.bytes.size) (plan : Timeline layout ordinary) :
    ∃ out, Reached plan linked initial packet start out (ivScript linked (places initial) packet) ∧
      Live linked initial packet out ∧ out.pc = resumePC linked 68 ∧
      EncodedByteList out.mem (initial.reg 10) packet ∧
      Bytes out.mem (initial.reg 12) (packetIV packet.bytes large).toList := by
  obtain ⟨localPath, called, mem, dst, src, length, _, stack, _, encoded⟩ := initial_iv entry size
  let pre := afterLength linked initial packet.bytes.size
  let args := initialIVState linked initial packet.bytes.size
  have header : pre.reg 19 = initial.reg 12 := (iv_shape pre).1.symm.trans dst
  have finish : ∀ {ready final : RegisterMachine} {out : CPU},
      CopyResult (copyProfile linked) layout ordinary (enteredState linked 68 args) out ready final →
      (∀ a, out.mem.rawPerm a = args.mem.rawPerm a) →
      Live linked initial packet out ∧ EncodedByteList out.mem (initial.reg 10) packet ∧
      Bytes out.mem (initial.reg 12) (packetIV packet.bytes large).toList := by
    intro ready final out copy raw
    have bytes := iv_copy_result (linked := linked) large encoded copy
    rw [header] at bytes
    exact ⟨(iv_live entry size copy raw).1, (iv_live entry size copy raw).2, bytes⟩
  dsimp only [args] at finish
  generalize initialIVState linked initial packet.bytes.size = q at localPath called mem dst src length stack finish
  have shared (a : Addr) (h : (scope linked initial packet.size).shared a) :
      q.mem.read8 a = initial.mem.read8 a := by rw [mem]; exact read8_of_cell _ (saveMemory_shared entry a h)
  have loaded : WrapperLoaded linked (linkedAddress linked) q.mem := by
    rw [mem, ← (setup_shape linked initial).2.2.2.2.2.2.2]; exact setup_loaded entry
  have cursor : Cursor layout ordinary start start initial :=
    ⟨env.view, fun _ _ => rfl, RAMFrame.refl _ _⟩
  obtain ⟨_, ran, next⟩ := Run.wrapper entry env cursor (fun _ => rfl) localPath plan 0
  have before : Reached plan linked initial packet start q
      [wrapper linked (places initial) .entry (initialIVSites linked packet.bytes.size)] := by
    rw [wrapper_eq (phase := .entry) (loc := places initial) ⟨rfl,rfl⟩ localPath (checked_iv _ _).1]
    exact ⟨_, _, ran, next⟩
  obtain ⟨_, _, out, path, copy, raw, pc, _⟩ := before.copy entry env (iv_space entry large)
    (offset := 68) (by decide) shared stack src dst (by rw [length]; rfl)
    localPath.permissions called loaded
  obtain ⟨live, input, vector⟩ := finish copy raw
  exact ⟨out, path, live, pc, input, vector⟩

end Discv5.PacketDecode.RISCV64
