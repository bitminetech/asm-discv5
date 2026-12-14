import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderKeep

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

theorem associated_iv_keep (s : CPU) (r : Reg) (keep : r ∈ ([2,18,19,20,21,22,23,24] : List Reg)) :
    (associatedIvArgs s).reg r = s.reg r := by
  have other : r ≠ 0 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 17 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨a,b,c,d,e,f,g⟩ := other
  simp only [associatedIvArgs, associatedIvOps, run, List.foldl_cons, List.foldl_nil, Instruction.step,
    reg_put, reg_advance, reg_write, if_neg a, if_neg b, if_neg c, if_neg d, if_neg e, if_neg f, if_neg g]

theorem associated_setup (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce)
    (state : StaticReady linked initial packet iv plain flag nonce s)
    (pc : s.pc = linkedAddress linked + 280#64) (len : (s.reg 24).toNat = authSize plain) :
    let out := associatedIvArgs s
    LogicalLocalPath linked (linkedAddress linked) s associatedIvSites out ∧
    StaticReady linked initial packet iv plain flag nonce out ∧
    (out.reg 24).toNat = authSize plain ∧
    HeaderArgs linked initial out 314 552 (initial.reg 12) iv.toList ∧
    Descriptor out.mem (initial.reg 12 + 528#64) 536#64 (BitVec.ofNat 64 (39 + authSize plain)) := by
  obtain ⟨path, called⟩ := associated_iv_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
    (by rw [state.live.header]; exact header_write_word entry state.live.rights 544 (by decide) (by decide))
    (by rw [state.live.header]; exact header_write_word entry state.live.rights 528 (by decide) (by decide))
    (by rw [state.live.header]; exact header_write_word entry state.live.rights 536 (by decide) (by decide))
  obtain ⟨dst, src, n, mem⟩ := associated_iv_shape s
  have keep := associated_iv_keep s
  dsimp only
  generalize associatedIvArgs s = q at path called dst src n mem keep ⊢
  have writes := associated_writes state.live.header mem
  have live := writes.live entry state.live (by decide) path.permissions path.read_carry
    (keep 2 (by decide)) (keep 18 (by decide)) (keep 19 (by decide)) (keep 20 (by decide)) (keep 21 (by decide))
  have next := state.written entry fields writes (by decide) (by decide) live
    (keep 22 (by decide)) (keep 23 (by decide))
  rw [state.live.header] at dst src
  refine ⟨path, next, (congrArg BitVec.toNat (keep 24 (by decide))).trans len,
    ⟨called, dst, src, ?_, next.vector, ?_⟩, ?_⟩
  · rw [n, Vector.length_toList]; rfl
  · rw [Vector.length_toList]; decide
  · have count : s.reg 24 + 39#64 = BitVec.ofNat 64 (39 + authSize plain) := by
      rw [Nat.add_comm, BitVec.ofNat_add, ← len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have desc := associated_descriptor s
    rw [← mem, state.live.header, count] at desc
    exact desc

end Discv5.PacketDecode.RISCV64
