import ImportedProofs.Discv5PacketDecode.RISCV64.CopyGrant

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

open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (codeRegion output pointer sourcePointer)
open Discv5.LoadBE.RISCV64 (textRegion byteLoan)
variable {offset n : Nat} {src dst : Addr}

structure Subspan (addr : Addr) (n : Nat) (parent : Crypto.Baseline.Region) : Prop where
  valid : (span addr n).Valid
  inside : ∀ a, (span addr n).Contains a → parent.Contains a

theorem slice_valid {parent : Crypto.Baseline.Region} (valid : parent.Valid)
    (i : Nat) (fit : i + n ≤ parent.bytes) :
    Subspan (parent.base + BitVec.ofNat 64 i) n parent := by
  have upper : parent.base.toNat + parent.bytes ≤ 2^64 := valid
  by_cases zero : n = 0
  · subst n
    refine ⟨?_, ?_⟩
    · change (parent.base + BitVec.ofNat 64 i).toNat + 0 ≤ 2^64
      exact Nat.le_of_lt (BitVec.isLt _)
    · intro a hit
      exact False.elim (Nat.not_lt.mpr hit.1 hit.2)
  have idx : i < 2^64 := by omega
  have sum : parent.base.toNat + i < 2^64 := by omega
  have base : (parent.base + BitVec.ofNat 64 i).toNat = parent.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt idx, Nat.mod_eq_of_lt sum]
  constructor
  · change (parent.base + BitVec.ofNat 64 i).toNat + n ≤ 2^64
    omega
  · intro a hit
    change (parent.base + BitVec.ofNat 64 i).toNat ≤ a.toNat ∧
      a.toNat < (parent.base + BitVec.ofNat 64 i).toNat + n at hit
    change parent.base.toNat ≤ a.toNat ∧ a.toNat < parent.base.toNat + parent.bytes
    omega

theorem stack_slice (entry : Entry linked initial packet node)
    (i : Nat) (fit : i + n ≤ 1152) :
    Subspan (frameBase initial + BitVec.ofNat 64 i) n (stackBuffer initial) := by
  have part := slice_valid (n := n) entry.stackAccess.valid (1488 + i)
    (by change 1488 + i + n ≤ 2640; omega)
  have base : (stackBuffer initial).base + BitVec.ofNat 64 1488 = frameBase initial := by
    change initial.reg 2 - 2640#64 + 1488#64 = _
    simp [frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, base] at part

theorem stack_to_header (entry : Entry linked initial packet node) (i j : Nat)
    (source : i + n ≤ 1152) (dest : j + n ≤ 1064) :
    CopySpace linked initial packet (frameBase initial + BitVec.ofNat 64 i)
      (initial.reg 12 + BitVec.ofNat 64 j) n := by
  have fromStack := stack_slice entry i source
  have toHeader := slice_valid (n := n) entry.headerAccess.valid j dest
  exact ⟨fromStack.valid, toHeader.valid, fun a h => .inr (.inr (fromStack.inside a h)),
    fun a h => .inl (toHeader.inside a h),
    fun a h k => entry.headerStack a ⟨toHeader.inside a k, fromStack.inside a h⟩⟩

theorem clear_to_header (entry : Entry linked initial packet node) (i j : Nat)
    (source : i + n ≤ 496) (dest : j + n ≤ 1064) :
    CopySpace linked initial packet (clearBase initial + BitVec.ofNat 64 i)
      (initial.reg 12 + BitVec.ofNat 64 j) n := by
  rw [clearBase, BitVec.add_assoc, show (656#64 : Addr) = BitVec.ofNat 64 656 by rfl, ← BitVec.ofNat_add]
  exact stack_to_header entry (656 + i) j (by omega) dest

end Discv5.PacketDecode.RISCV64
