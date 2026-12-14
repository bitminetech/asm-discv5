import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderCopy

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

structure NonceSetup (linked : LinkedImage) (initial : CPU) (packet : ByteList) (iv : Block)
    (plain : List UInt8) (flag : UInt8) (nonce : Vector UInt8 12) (t : CPU) : Prop where
  live : Live linked initial packet t
  args : HeaderArgs linked initial t 232 16 (clearBase initial + 9#64) nonce.toList
  plainBytes : Bytes t.mem (clearBase initial) plain
  vector : Bytes t.mem (initial.reg 12) iv.toList
  flagValue : t.mem.read64 (initial.reg 12 + 32#64) = flag.toBitVec.zeroExtend 64
  clear : t.reg 22 = clearBase initial
  kind : t.reg 23 = flag.toBitVec.zeroExtend 64

theorem nonce_keep (s : CPU) (r : Reg) (h : r ∈ ([2,18,19,20,21,22] : List Reg)) :
    (nonceArgs s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (config := {decide := true}) [nonceArgs, nonceInstructions, run, Instruction.step, reg_put, reg_advance]

theorem nonce_resources {q : CPU} (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce) (live : Live linked initial packet s)
    (clear : s.reg 22 = clearBase initial)
    (bytes : Bytes s.mem (clearBase initial) plain) (vector : Bytes s.mem (initial.reg 12) iv.toList)
    (path : LogicalLocalPath linked (linkedAddress linked) s noncePrelude q)
    (call : q.pc = linkedAddress linked + 232#64)
    (shape : q.reg 10 = s.reg 19 + 16#64 ∧ q.reg 11 = s.reg 22 + 9#64 ∧
      q.reg 12 = 12#64 ∧ q.reg 23 = (s.mem.read8 (s.reg 22 + 8#64)).zeroExtend 64 ∧
      q.mem = s.mem.write64 (s.reg 19 + 32#64) ((s.mem.read8 (s.reg 22 + 8#64)).zeroExtend 64))
    (keep : ∀ r ∈ ([2,18,19,20,21,22] : List Reg), q.reg r = s.reg r) :
    NonceSetup linked initial packet iv plain flag nonce q := by
  obtain ⟨dst, src, count, kind, mem⟩ := shape
  rw [live.header, clear, fields.flag_byte bytes] at mem
  rw [clear, fields.flag_byte bytes] at kind
  rw [live.header] at dst
  rw [clear] at src
  have writes : HeaderWrites initial s q 32 40 := by
    intro a away
    rw [mem]
    apply Crypto.ARM64.Imported.read8_write64_outside_ne
    intro i h
    rw [BitVec.add_assoc, show (32#64 : Addr) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add] at h
    exact away _ (by omega) (by omega) h
  have word : q.mem.read64 (initial.reg 12 + 32#64) = flag.toBitVec.zeroExtend 64 := by
    rw [mem, Discv5.Reseed.RISCV64.read64_write64]
  have next := writes.live entry live (by decide) path.permissions path.read_carry
    (keep 2 (by decide)) (keep 18 (by decide)) (keep 19 (by decide))
    (keep 20 (by decide)) (keep 21 (by decide))
  have decoded := writes.clear entry (by decide) fields.range.2 bytes
  refine ⟨next, ⟨call, dst, src, ?_, ?_, ?_⟩, decoded, writes.iv_bytes (by decide) (by decide) vector,
    word, (keep 22 (by decide)).trans clear, kind⟩
  · rw [count, Vector.length_toList]; rfl
  · rw [fields.data]
    exact bytes_slice (s := q) decoded 9 12
  · rw [Vector.length_toList]; decide

theorem nonce_setup (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce) (live : Live linked initial packet s)
    (pc : s.pc = linkedAddress linked + 214#64) (clear : s.reg 22 = clearBase initial)
    (bytes : Bytes s.mem (clearBase initial) plain) (vector : Bytes s.mem (initial.reg 12) iv.toList) :
    LogicalLocalPath linked (linkedAddress linked) s noncePrelude (nonceArgs s) ∧
    NonceSetup linked initial packet iv plain flag nonce (nonceArgs s) := by
  obtain ⟨path, call⟩ := nonce_args_executed pc (live.loaded entry)
    ((sameExec live.rights _ _).trans entry.wrapperExec)
    (by rw [clear]; exact byte_granted (s := s) (clear_read (i := 8) entry live (by decide)))
    (by rw [live.header]; exact header_write_word entry live.rights 32 (by decide) (by decide))
  exact ⟨path, nonce_resources entry fields live clear bytes vector path call
    (nonce_args_shape s) (nonce_keep s)⟩

end Discv5.PacketDecode.RISCV64
