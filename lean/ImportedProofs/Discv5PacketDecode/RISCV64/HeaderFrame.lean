import ImportedProofs.Discv5PacketDecode.RISCV64.LiveReturn
import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderGrants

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

/-- Every changed byte lies in the half-open output interval [lo,hi). -/
def HeaderWrites (initial s t : CPU) (lo hi : Nat) : Prop :=
  ∀ a, (∀ i, lo ≤ i → i < hi → a ≠ initial.reg 12 + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a

variable {lo hi : Nat} {plain : List UInt8}

theorem HeaderWrites.outside (entry : Entry linked initial packet node)
    (writes : HeaderWrites initial s t lo hi) (bound : hi ≤ 1064)
    (p : Addr) (away : ¬ (headerBuffer initial).Contains p) : t.mem.read8 p = s.mem.read8 p := by
  apply writes
  intro i _ fit eq
  apply away
  rw [eq]
  exact caller_region_contains_offset (headerBuffer initial) entry.headerAccess.valid i (fit.trans_le bound)

theorem HeaderWrites.stack (entry : Entry linked initial packet node)
    (writes : HeaderWrites initial s t lo hi) (bound : hi ≤ 1064)
    (p : Addr) (cell : (stackBuffer initial).Contains p) : t.mem.read8 p = s.mem.read8 p :=
  writes.outside entry bound p (fun h => entry.headerStack p ⟨h, cell⟩)

theorem HeaderWrites.clear (entry : Entry linked initial packet node)
    (writes : HeaderWrites initial s t lo hi) (bound : hi ≤ 1064)
    (size : plain.length ≤ 496) (bytes : Bytes s.mem (clearBase initial) plain) :
    Bytes t.mem (clearBase initial) plain := by
  intro i fit
  refine (writes.stack entry bound _ ?_).trans (bytes i fit)
  rw [clearBase, BitVec.add_assoc, show (656#64 : Addr) = BitVec.ofNat 64 656 from rfl, ← BitVec.ofNat_add]
  exact frame_byte_stack entry _ (by omega)

theorem HeaderWrites.byte (writes : HeaderWrites initial s t lo hi) (bound : hi ≤ 1064)
    {j : Nat} (fit : j < 1064) (away : j < lo ∨ hi ≤ j) :
    t.mem.read8 (initial.reg 12 + BitVec.ofNat 64 j) =
      s.mem.read8 (initial.reg 12 + BitVec.ofNat 64 j) := by
  apply writes
  intro i lower upper eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show i < 2^64 by omega)] at same
  omega

theorem HeaderWrites.bytes (writes : HeaderWrites initial s t lo hi) (bound : hi ≤ 1064)
    (j : Nat) (fit : j + plain.length ≤ 1064) (away : j + plain.length ≤ lo ∨ hi ≤ j)
    (prev : Bytes s.mem (initial.reg 12 + BitVec.ofNat 64 j) plain) :
    Bytes t.mem (initial.reg 12 + BitVec.ofNat 64 j) plain := by
  intro i h
  apply Eq.trans _ (prev i h)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact writes.byte bound (by omega) (by omega)

theorem HeaderWrites.word (writes : HeaderWrites initial s t lo hi) (bound : hi ≤ 1064)
    (j : Nat) (fit : j + 8 ≤ 1064) (away : j + 8 ≤ lo ∨ hi ≤ j) :
    t.mem.read64 (initial.reg 12 + BitVec.ofNat 64 j) =
      s.mem.read64 (initial.reg 12 + BitVec.ofNat 64 j) := by
  apply Discv5.Reseed.RISCV64.read64_of_bytes
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact writes.byte bound (by omega) (by omega)

theorem HeaderWrites.live (entry : Entry linked initial packet node)
    (prev : Live linked initial packet s)
    (writes : HeaderWrites initial s t lo hi) (bound : hi ≤ 1064)
    (rights : SamePermission s t) (reads : ReadCarry s.mem t.mem)
    (stack : t.reg 2 = s.reg 2) (key : t.reg 18 = s.reg 18) (header : t.reg 19 = s.reg 19)
    (payload : t.reg 20 = s.reg 20) (len : t.reg 21 = s.reg 21) :
    Live linked initial packet t :=
  ⟨fun a => (prev.rights a).trans (rights a), prev.reads.trans reads,
    fun a h => (writes.outside entry bound a (fun hit => entry.exclusive _ (.inl hit) h)).trans
      (prev.shared a h),
    fun a h => (writes.stack entry bound a (saved_inside_stack entry h)).trans (prev.saves a h),
    stack.trans prev.stack, key.trans prev.node, header.trans prev.header, payload.trans prev.payload,
    (congrArg BitVec.toNat len).trans prev.length⟩

end Discv5.PacketDecode.RISCV64
