import ImportedProofs.Discv5PacketDecode.RISCV64.CtrRun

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

open Discv5.MessageDecrypt.RISCV64 (restore_permission restore_lazy)
open Crypto.HMACSHA256 (regionSlices_disjoint)

theorem restore_reads (s out : CPU) : ReadCarry s.mem (restoreRights s out).mem := by
  intro a n h
  have same := restore_permission s out
  have read (a : Addr) (n : Nat) :
      (restoreRights s out).mem.allPerm (·.r) a n = s.mem.allPerm (·.r) a n ∧
      (restoreRights s out).mem.allNoLazyFree a n = true := by
    induction n generalizing a with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      obtain ⟨perms, eager⟩ := ih (a + 1#64)
      simp [Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, ← same a, restore_lazy, perms, eager]
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(read a n).1.trans h.1, (read a n).2⟩

theorem saved_words_bytes (initial : CPU) (memory : Memory)
    (same : ∀ p, (savedBuffer initial).Contains p →
      memory.read8 p = (saveMemory initial).read8 p)
    (valid : (savedBuffer initial).Valid) :
    ∀ i, i < 13 → memory.read64 (frameBase initial + BitVec.ofNat 64 (8 * i)) =
      savedWord initial i := by
  intro i present
  let address := frameBase initial + BitVec.ofNat 64 (8 * i)
  have loaded : (saveMemory initial).read64 address = savedWord initial i :=
    Crypto.HMACSHA256.ARM64.writeWords_word initial.mem (frameBase initial) (savedWord initial)
      13 i present (by decide)
  apply Eq.trans _ loaded
  apply Discv5.Reseed.RISCV64.read64_of_bytes
  intro k
  change memory.read8 (frameBase initial + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val) =
    (saveMemory initial).read8 (frameBase initial + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val)
  have fit : 8 * i + k.val < (savedBuffer initial).bytes := by
    change 8 * i + k.val < 104
    have inside := k.isLt
    omega
  apply same
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← saved_base]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ fit

theorem ctr_writes_temp (entry : Entry linked initial packet node) (regs : CtrRegisters initial s)
    {a : Addr} (hit : (ctrLoan linked s).exclusive a) : Temp initial a := by
  obtain ⟨_, stack, _, _, output, _⟩ := ctr_stack_parts entry regs
  obtain ⟨allocation, _, _, dest, _⟩ := ctr_region_addresses regs
  rcases hit with low | high
  · refine ⟨stack a low, fun saved => ?_⟩
    rw [allocation] at low
    exact regionSlices_disjoint _ 0 1488 1488 104 entry.stackAccess.valid
      (by decide) (by change 1488 + 104 ≤ 2640; decide) a ⟨low, saved⟩
  · refine ⟨output a high, fun saved => ?_⟩
    rw [dest] at high
    exact regionSlices_disjoint _ 1488 104 2120 520 entry.stackAccess.valid
      (by decide) (by change 2120 + 520 ≤ 2640; decide) a ⟨saved, high⟩

end Discv5.PacketDecode.RISCV64
