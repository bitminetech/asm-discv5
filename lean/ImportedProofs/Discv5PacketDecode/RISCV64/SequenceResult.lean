import ImportedProofs.Discv5PacketDecode.RISCV64.SequenceInput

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
variable {iv' : Block} {flag : UInt8} {nonce : Vector UInt8 12} {data assoc : List UInt8}
  {count : Nat}
open Discv5.Reseed.RISCV64 (readView)
open Discv5.LoadBE.RISCV64 (inputBytes)

theorem sequence_return (state : AuthState linked initial packet iv 1 nonce data assoc s)
    (size : data.length = 24) (src : s.reg 10#5 = authBase initial + 16#64)
    (result : t = loadBEEnding (loadBEEntered linked s) loadBEPlan)
    (mem : t.mem = s.mem) (position : t.pc = resumePC linked loadBESite)
    (value : (t.reg 10#5).toNat =
      Discv5.LoadBE.reference (inputBytes (readView s.mem layout.observed layout.observed) (s.reg 10#5) 8)) :
    AuthState linked initial packet iv 1 nonce data assoc t ∧ t.pc = linkedAddress linked + 414#64 ∧
    t.reg 10 = (whoSequence data).toBitVec := by
  refine ⟨state.readonly mem ?_, ?_, sequence_value (layout := layout) state size src value⟩
  · intro r h
    rw [result]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have other : r ≠ 1 ∧ r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 := by
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨a,b,c,d,e⟩ := other
    rw [load_be_preserves _ _ _ b c d e, loadBEEntered, entered_reg _ _ _ _ a]
  · rw [position, resumePC, callPC, BitVec.add_assoc]; rfl

theorem who_result (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 1 nonce data assoc s)
    (record : RecordDescriptor initial s 0) (size : data.length = 24)
    (id : Bytes s.mem (initial.reg 12 + 72#64) (data.take 16))
    (pc : s.pc = linkedAddress linked + 414#64) (value : s.reg 10 = (whoSequence data).toBitVec) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s ([sites6[8]] ++ finishSites .who) out ∧
      Success initial (sequenceStore s) out (authReference iv 1 nonce data assoc) := by
  obtain ⟨path, jump⟩ := sequence_store_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
    (by rw [state.live.header]; exact header_write_word entry state.live.rights 88 (by decide) (by decide))
  obtain ⟨mem, regs⟩ := sequence_store_shape s
  generalize sequenceStore s = q at path jump mem regs ⊢
  rw [state.live.header, value] at mem
  obtain ⟨writes, seq⟩ := header_store (s := s) (t := q) (initial := initial) (lo := 88) mem
  have live := writes.live entry state.live (by decide) path.permissions path.read_carry
    (regs 2) (regs 18) (regs 19) (regs 20) (regs 21)
  have next := state.written entry writes (by decide) (by decide) live (regs 22) (regs 23) (regs 24)
  have desc : RecordDescriptor initial q 0 :=
    writes.descriptor (by decide) 200 (by decide) (by decide) record
  have length : (data.take 16).length = 16 := by rw [List.length_take, size]; decide
  obtain ⟨challenge, valid, bytes⟩ := vectorOf_exists length
  have ref : authReference iv 1 nonce data assoc =
      some ⟨iv, nonce, .whoareyou challenge (whoSequence data), assoc⟩ := by
    rw [authReference, v4_challenge, if_pos size, valid]; rfl
  obtain ⟨out, finish, ret⟩ := auth_finish .who entry next.live jump
  have proof := accepted_header ret ref (next.output rfl (by
    change Bytes q.mem (initial.reg 12 + 72#64) challenge.toList ∧ _
    rw [bytes]
    exact ⟨writes.bytes (by decide) 72 (by omega) (by omega) id, seq⟩) desc.empty)
  exact ⟨out, path.append finish, proof⟩

end Discv5.PacketDecode.RISCV64
