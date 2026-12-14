import ImportedProofs.Discv5PacketDecode.RISCV64.AuthBranch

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
variable {stage : AuthCopyStage} {chunk : List UInt8} {dst off : Nat}

structure AuthMove (stage : AuthCopyStage) (data chunk : List UInt8) (dst off : Nat) : Prop where
  dest : stage.fields.1 = BitVec.ofNat 64 dst
  src : stage.fields.2.1 = BitVec.ofNat 64 off
  len : stage.fields.2.2.toNat = chunk.length
  bytes : chunk = (data.drop off).take chunk.length
  lower : 40 ≤ dst
  upper : dst + chunk.length ≤ 200

theorem AuthMove.prepare (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv flag nonce data assoc s)
    (move : AuthMove stage data chunk dst off)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 stage.start) :
    LogicalLocalPath linked (linkedAddress linked) s stage.block (stage.args s) ∧
    AuthState linked initial packet iv flag nonce data assoc (stage.args s) ∧
    HeaderArgs linked initial (stage.args s) stage.stop dst (authBase initial + BitVec.ofNat 64 off) chunk ∧
    (stage.args s).mem = s.mem := by
  obtain ⟨path, call⟩ := auth_copy_executed stage pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
  obtain ⟨dest, source, count, mem, same⟩ := auth_copy_shape stage s
  generalize stage.args s = q at path call dest source count mem same ⊢
  rw [state.live.header, move.dest] at dest
  rw [state.src, move.src] at source
  refine ⟨path, state.readonly mem ?_, ⟨call, dest, source, ?_, ?_, move.upper.trans (by decide)⟩, mem⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply same <;> decide
  · rw [count]; exact move.len
  · rw [mem, move.bytes]
    exact bytes_slice (s := s) state.input off _

theorem AuthMove.copied (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv flag nonce data assoc s)
    (move : AuthMove stage data chunk dst off)
    (copy : HeaderCopied linked initial packet s t stage.stop dst chunk) :
    AuthState linked initial packet iv flag nonce data assoc t :=
  state.written entry copy.writes move.lower (move.upper.trans (by decide)) copy.live
    (copy.keep 22 (by decide)) (copy.keep 23 (by decide)) (copy.keep 24 (by decide))

theorem AuthMove.keep_record
    (move : AuthMove stage data chunk dst off)
    (copy : HeaderCopied linked initial packet s t stage.stop dst chunk)
    (record : RecordDescriptor initial s count) : RecordDescriptor initial t count :=
  copy.writes.descriptor (move.upper.trans (by decide)) 200 (by decide) (.inr move.upper) record

theorem AuthMove.preserved {earlier : List UInt8} (move : AuthMove stage data chunk dst off)
    (copy : HeaderCopied linked initial packet s t stage.stop dst chunk)
    (k : Nat) (apart : k + earlier.length ≤ dst)
    (bytes : Bytes s.mem (initial.reg 12 + BitVec.ofNat 64 k) earlier) :
    Bytes t.mem (initial.reg 12 + BitVec.ofNat 64 k) earlier := by
  have fit := move.upper
  exact copy.writes.bytes (by omega) k (by omega) (.inl apart) bytes

end Discv5.PacketDecode.RISCV64
