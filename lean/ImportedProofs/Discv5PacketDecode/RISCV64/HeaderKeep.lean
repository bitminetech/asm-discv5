import ImportedProofs.Discv5PacketDecode.RISCV64.EnvelopeStage
import ImportedProofs.Discv5PacketDecode.RISCV64.Descriptor
import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderAction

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

variable {lo hi j : Nat} {size count : BitVec 64}

theorem HeaderWrites.header_fixed (writes : HeaderWrites initial s t lo hi)
    (low : 40 ≤ lo) (bound : hi ≤ 1064)
    (vector : Bytes s.mem (initial.reg 12) iv.toList)
    (data : Bytes s.mem (initial.reg 12 + 16#64) nonce.toList)
    (kind : s.mem.read64 (initial.reg 12 + 32#64) = flag.toBitVec.zeroExtend 64) :
    Bytes t.mem (initial.reg 12) iv.toList ∧ Bytes t.mem (initial.reg 12 + 16#64) nonce.toList ∧
    t.mem.read64 (initial.reg 12 + 32#64) = flag.toBitVec.zeroExtend 64 := by
  refine ⟨writes.iv_bytes (by omega) bound vector, writes.bytes bound 16 ?_ ?_ data,
    (writes.word bound 32 (by decide) (by omega)).trans kind⟩
  all_goals rw [Vector.length_toList]; omega

theorem StaticReady.written (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce)
    (state : StaticReady linked initial packet iv plain flag nonce s)
    (writes : HeaderWrites initial s t lo hi) (low : 40 ≤ lo) (bound : hi ≤ 1064)
    (live : Live linked initial packet t)
    (clear : t.reg 22 = s.reg 22) (kind : t.reg 23 = s.reg 23) :
    StaticReady linked initial packet iv plain flag nonce t := by
  obtain ⟨vector, data, value⟩ := writes.header_fixed low bound state.vector state.nonceBytes state.flagValue
  exact ⟨live, writes.clear entry bound fields.range.2 state.plainBytes, vector, data, value,
    clear.trans state.clear, kind.trans state.kind⟩

theorem HeaderWrites.descriptor (writes : HeaderWrites initial s t lo hi) (bound : hi ≤ 1064)
    (j : Nat) (fit : j + 24 ≤ 1064) (away : j + 24 ≤ lo ∨ hi ≤ j)
    (desc : Descriptor s.mem (initial.reg 12 + BitVec.ofNat 64 j) size count) :
    Descriptor t.mem (initial.reg 12 + BitVec.ofNat 64 j) size count := by
  refine ⟨(writes.word bound j (by omega) (by omega)).trans desc.size, ?_, ?_⟩
  · apply Eq.trans _ desc.offset
    rw [BitVec.add_assoc, show (8#64 : Addr) = BitVec.ofNat 64 8 by rfl, ← BitVec.ofNat_add]
    exact writes.word bound (j+8) (by omega) (by omega)
  · apply Eq.trans _ desc.countValue
    rw [BitVec.add_assoc, show (16#64 : Addr) = BitVec.ofNat 64 16 by rfl, ← BitVec.ofNat_add]
    exact writes.word bound (j+16) (by omega) (by omega)

theorem Fields.accepted (fields : Fields packet node iv plain flag nonce)
    (ok : ¬ badSize packet.bytes.size flag (authSize plain)) :
    23 + authSize plain ≤ plain.length ∧ authSize plain ≤ 473 := by
  unfold badSize at ok
  rw [fields.extent]
  omega

theorem length_plus {val : BitVec 64} {n j : Nat} (len : val.toNat = n) (small : n + j < 2^64) :
    (val + BitVec.ofNat 64 j).toNat = j + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
    len, Nat.mod_eq_of_lt small, Nat.add_comm]

end Discv5.PacketDecode.RISCV64
