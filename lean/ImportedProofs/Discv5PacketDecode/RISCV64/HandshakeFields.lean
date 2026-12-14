import ImportedProofs.Discv5PacketDecode.RISCV64.RecordLength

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
def signatureBytes (data : List UInt8) := (data.drop 34).take 64
def ephemeralBytes (data : List UInt8) := (data.drop 98).take 33

structure HandshakeFields (initial s : CPU) (data : List UInt8) : Prop where
  id : Bytes s.mem (initial.reg 12 + 40#64) (data.take 32)
  signature : Bytes s.mem (initial.reg 12 + 96#64) (signatureBytes data)
  ephemeral : Bytes s.mem (initial.reg 12 + 160#64) (ephemeralBytes data)
  record : RecordDescriptor initial s (data.length - 131)

theorem HandshakeFields.readonly (h : HandshakeFields initial s data) (mem : t.mem = s.mem) :
    HandshakeFields initial t data := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem]; exact h.id
  · rw [mem]; exact h.signature
  · rw [mem]; exact h.ephemeral
  · unfold RecordDescriptor; rw [mem]; exact h.record

theorem handshake_record_args (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 2 nonce data assoc s)
    (fit : handshakeFits data)
    (pc : s.pc = linkedAddress linked + 520#64) (values : HandshakeFields initial s data) :
    let out := recordCopyArgs s
    LogicalLocalPath linked (linkedAddress linked) s recordCopySites out ∧
    AuthState linked initial packet iv 2 nonce data assoc out ∧ HandshakeFields initial out data ∧
    HeaderArgs linked initial out 532 224 (authBase initial + 131#64) (data.drop 131) := by
  obtain ⟨path, call⟩ := record_copy_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec) (read_record_length entry state)
  obtain ⟨dst, src, len, mem, same⟩ := record_copy_shape s
  dsimp only
  generalize recordCopyArgs s = q at path call dst src len mem same ⊢
  rw [state.live.header] at dst len
  rw [state.src] at src
  have count := values.record.countValue
  rw [BitVec.add_assoc, show (200#64 : Addr) + 16#64 = 216#64 by decide] at count
  have bound := fit.2.2.2
  refine ⟨path, state.readonly mem ?_, values.readonly mem, ⟨call, dst, src, ?_, ?_, ?_⟩⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply same <;> decide
  · rw [len, count, BitVec.toNat_ofNat, List.length_drop, Nat.mod_eq_of_lt (by omega)]
  · have bytes := bytes_slice (s := s) state.input 131 (data.drop 131).length
    rw [List.take_length] at bytes
    rw [mem]; exact bytes
  · rw [List.length_drop]; omega

theorem handshake_copied (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 2 nonce data assoc s)
    (fit : handshakeFits data) (values : HandshakeFields initial s data)
    (copy : HeaderCopied linked initial packet s t 532 224 (data.drop 131)) :
    AuthState linked initial packet iv 2 nonce data assoc t ∧
    Bytes t.mem (initial.reg 12 + 40#64) (data.take 32) ∧
    Bytes t.mem (initial.reg 12 + 96#64) (signatureBytes data) ∧
    Bytes t.mem (initial.reg 12 + 160#64) (ephemeralBytes data) ∧
    HeaderList t.mem (initial.reg 12 + 200#64) 324 (data.drop 131) := by
  have upper := fit.2.2.2
  have high : 224 + (data.drop 131).length ≤ 528 := by rw [List.length_drop]; omega
  have bound := high.trans (show 528 ≤ 1064 by decide)
  have writes := copy.writes
  obtain ⟨sender, signature, key, size⟩ := handshake_field_lengths fit
  change (signatureBytes data).length = 64 at signature
  change (ephemeralBytes data).length = 33 at key
  refine ⟨state.written entry writes (by decide) high copy.live
    (copy.keep 22 (by decide)) (copy.keep 23 (by decide)) (copy.keep 24 (by decide)),
    writes.bytes bound 40 (by omega) (by omega) values.id,
    writes.bytes bound 96 (by omega) (by omega) values.signature,
    writes.bytes bound 160 (by omega) (by omega) values.ephemeral, ⟨?_, ?_⟩⟩
  · rw [size]
    exact writes.descriptor bound 200 (by decide) (by omega) values.record
  · rw [BitVec.add_assoc]; exact copy.copied

end Discv5.PacketDecode.RISCV64
