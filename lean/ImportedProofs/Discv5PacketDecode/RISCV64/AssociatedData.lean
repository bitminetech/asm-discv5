import ImportedProofs.Discv5PacketDecode.RISCV64.AssociatedSetup
import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderList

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

open EthLibPacket.Networking.Discv5 (Authdata PROTOCOL_ID mask)
variable {plain : List UInt8} {flag : UInt8} {nonce : Vector UInt8 12}
variable {m1 m2 m3 : RegisterMachine} {site : Site} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))}

theorem associated_data_keep (s : CPU) (r : Reg) (other : r ≠ 11) (other' : r ≠ 12) :
    (associatedDataArgs s).reg r = s.reg r := by
  by_cases zero : r = 0
  · subst r; rfl
  simp only [associatedDataArgs, associatedDataOps, run, List.foldl_cons, List.foldl_nil, Instruction.step,
    reg_put, reg_advance, if_neg zero, if_neg other, if_neg other']

theorem associated_data_setup (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce)
    (state : StaticReady linked initial packet iv plain flag nonce s)
    (ok : ¬ badSize packet.bytes.size flag (authSize plain))
    (len : (s.reg 24).toNat = authSize plain)
    (desc : Descriptor s.mem (initial.reg 12 + 528#64) 536#64 (BitVec.ofNat 64 (39 + authSize plain)))
    (copy : HeaderAction layout ordinary linked initial packet 314 552 (initial.reg 12) iv.toList
      s t m1 m2 m3 site peer peers) :
    let out := associatedDataArgs t
    LogicalLocalPath linked (linkedAddress linked) t associatedDataSites out ∧
    StaticReady linked initial packet iv plain flag nonce out ∧
    (out.reg 24).toNat = authSize plain ∧
    HeaderArgs linked initial out 324 568 (clearBase initial) (plain.take (23 + authSize plain)) ∧
    Descriptor out.mem (initial.reg 12 + 528#64) 536#64 (BitVec.ofNat 64 (39 + authSize plain)) ∧
    Bytes out.mem (initial.reg 12 + 552#64) iv.toList := by
  have writes := copy.frame.writes
  rw [Vector.length_toList] at writes
  have before := state.written entry fields writes (by decide) (by decide) copy.frame.live
    (copy.frame.keep 22 (by decide)) (copy.frame.keep 23 (by decide))
  have size := (congrArg BitVec.toNat (copy.frame.keep 24 (by decide))).trans len
  have pc : t.pc = linkedAddress linked + 318#64 := by
    rw [copy.frame.returned, resumePC, callPC, BitVec.add_assoc]; rfl
  obtain ⟨path, called⟩ := associated_data_executed pc (before.live.loaded entry)
    ((sameExec before.live.rights _ _).trans entry.wrapperExec)
  obtain ⟨dst, src, n, mem⟩ := associated_data_shape t
  have keep := associated_data_keep t
  dsimp only
  generalize associatedDataArgs t = q at path called dst src n mem keep ⊢
  have next : StaticReady linked initial packet iv plain flag nonce q := by
    apply before.readonly mem
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply keep <;> decide
  rw [copy.advanced, Vector.length_toList] at dst
  rw [before.clear] at src
  obtain ⟨fit, small⟩ := fields.accepted ok
  refine ⟨path, next, (congrArg BitVec.toNat (keep 24 (by decide) (by decide))).trans size,
    ⟨called, dst, src, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [n, List.length_take, Nat.min_eq_left fit]
    exact length_plus (j := 23) size (by omega)
  · intro i h
    rw [List.getElem_take]
    exact next.plainBytes i (by rw [List.length_take] at h; omega)
  · rw [List.length_take]; omega
  · rw [mem]
    exact writes.descriptor (by decide) 528 (by decide) (by decide) desc
  · rw [mem]; exact copy.frame.copied

end Discv5.PacketDecode.RISCV64
