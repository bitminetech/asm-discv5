import ImportedProofs.Discv5PacketDecode.RISCV64.HandshakeStages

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
theorem record_length (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 2 nonce data assoc s)
    (pc : s.pc = linkedAddress linked + 470#64)
    (remaining : s.reg 5 = BitVec.ofNat 64 (data.length - 131))
    (orig : RecordDescriptor initial s 0) :
    let out := recordCountStore s
    LogicalLocalPath linked (linkedAddress linked) s [sites7[3]] out ∧
    AuthState linked initial packet iv 2 nonce data assoc out ∧ RecordDescriptor initial out (data.length - 131) ∧
    out.pc = linkedAddress linked + 474#64 := by
  obtain ⟨path, next, mem⟩ := record_count_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
    (by rw [state.live.header]; exact header_write_word entry state.live.rights 216 (by decide) (by decide))
  have regs : ∀ r, (recordCountStore s).reg r = s.reg r := fun _ => rfl
  dsimp only
  generalize recordCountStore s = q at path next mem regs ⊢
  rw [state.live.header, remaining] at mem
  obtain ⟨writes, word⟩ := header_store (s := s) (t := q) (initial := initial) (lo := 216) mem
  have live := writes.live entry state.live (by decide) path.permissions path.read_carry
    (regs 2) (regs 18) (regs 19) (regs 20) (regs 21)
  refine ⟨path, state.written entry writes (by decide) (by decide) live (regs 22) (regs 23) (regs 24),
    ⟨(writes.word (by decide) 200 (by decide) (by decide)).trans orig.size, ?_, ?_⟩, next⟩
  · apply Eq.trans _ orig.offset
    rw [BitVec.add_assoc]
    exact writes.word (by decide) 208 (by decide) (by decide)
  · rw [BitVec.add_assoc]; exact word

theorem read_record_length (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv flag nonce data assoc s) :
    (Access.read (s.reg 19 + 216#64) .double).permitted s.mem = true := by
  rw [state.live.header]
  apply header_read_word entry state.live.rights 216 (by decide) (by decide)
  intro i h
  have cell := caller_region_contains_offset (headerBuffer initial) entry.headerAccess.valid
    (216 + i) (by change 216 + i < 1064; omega)
  have read := state.live.reads _ 1 (entry.headerAccess.bytes _ cell)
  change s.mem.canRead (initial.reg 12 + BitVec.ofNat 64 (216 + i)) 1 = true at read
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at read
  simp only [Arm64.Memory.canRead, Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true',
    and_true] at read
  exact read.2

end Discv5.PacketDecode.RISCV64
