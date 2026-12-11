import ImportedProofs.Discv5HashRISCV64.PrefixMemory
import ImportedProofs.Discv5HashRISCV64.CopyBridge
import ImportedProofs.Discv5HashRISCV64.VirtualCall
import ImportedProofs.Discv5HashRISCV64.KeccakCall

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projectedCPU projectedMemory projected_reg
  copy_virtual_state copy_output_cell copy_preserved_cell projected_permissions_rwx
  read64_of_bytes writesAddress local_frame)
open Discv5.Copy.RISCV64 (Placement Entry Call outputBacking)
open Crypto.HMACSHA256 (EncodedByteList)

set_option maxHeartbeats 1100000
set_option maxRecDepth 1000000

def rawBytes (s : CPU) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (s.reg 11).toNat =>
    UInt8.ofBitVec (s.mem.read8 (s.reg 10 + BitVec.ofNat 64 i.val))⟩

def hashMessage (s : CPU) : Crypto.Reference.ByteList :=
  ⟨328,24,rawBytes s⟩

theorem rawBytes_size (s : CPU) : (rawBytes s).size = (s.reg 11).toNat := by
  simp [rawBytes, ByteArray.size]

theorem message_size (s : CPU) : (hashMessage s).bytes.size = (s.reg 11).toNat := rawBytes_size s

theorem message_valid (s : CPU) (length : (s.reg 11).toNat ≤ 304) :
    (hashMessage s).WellFormed := by
  have bound := message_size s
  unfold Crypto.Reference.ByteList.WellFormed
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 328 ∧ (hashMessage s).bytes.size ≤ 328 - 24
  omega

theorem message_byte (s : CPU) (i : Fin (s.reg 11).toNat) :
    ( (hashMessage s).bytes[i.val]!).toBitVec = s.mem.read8 (s.reg 10 + BitVec.ofNat 64 i.val) := by
  unfold hashMessage rawBytes
  simp

attribute [local irreducible] prefixState headerMemory
def copyEntered (linked : LinkedImage) (s : CPU) : CPU :=
  enteredState linked .copy (prefixState linked s)

noncomputable def copiedState (layout : TranslatedMemory) (native : RegisterMachine) (s : CPU) : CPU :=
  projectedCPU native (projectedMemory layout native (headerMemory s))

theorem copyEntered_memory (linked : LinkedImage) (s : CPU) : (copyEntered linked s).mem = headerMemory s := by
  have same (t : CPU) : (enteredState linked .copy t).mem = t.mem := rfl
  change (enteredState linked .copy (prefixState linked s)).mem = _
  rw [same, prefix_mem]

theorem copyEntered_input (linked : LinkedImage) (s : CPU) :
    (copyEntered linked s).reg 2 = wrapperFrame s ∧
    (copyEntered linked s).reg 9 = s.reg 12 ∧ (copyEntered linked s).reg 18 = s.reg 13 ∧
    (copyEntered linked s).reg 10 = wrapperFrame s + 136#64 ∧
    (copyEntered linked s).reg 11 = s.reg 10 ∧ (copyEntered linked s).reg 12 = s.reg 11 ∧
    (copyEntered linked s).reg 1 = resumePC linked .copy := by
  obtain ⟨sp,digest,selector,destination,source,length⟩ := prefix_regs linked s
  change ((prefixState linked s).put 1 (resumePC linked .copy)).reg 2 = wrapperFrame s ∧
    ((prefixState linked s).put 1 (resumePC linked .copy)).reg 9 = s.reg 12 ∧
    ((prefixState linked s).put 1 (resumePC linked .copy)).reg 18 = s.reg 13 ∧
    ((prefixState linked s).put 1 (resumePC linked .copy)).reg 10 = wrapperFrame s + 136#64 ∧
    ((prefixState linked s).put 1 (resumePC linked .copy)).reg 11 = s.reg 10 ∧
    ((prefixState linked s).put 1 (resumePC linked .copy)).reg 12 = s.reg 11 ∧
    ((prefixState linked s).put 1 (resumePC linked .copy)).reg 1 = resumePC linked .copy
  have kept (r : Reg) (zero : r ≠ 0) (link : r ≠ 1) :
      ((prefixState linked s).put 1 (resumePC linked .copy)).reg r = (prefixState linked s).reg r := by
    simp only [reg_put, if_neg zero, if_neg link]
  have ra : ((prefixState linked s).put 1 (resumePC linked .copy)).reg 1 = resumePC linked .copy := by
    rw [reg_put, if_neg (by decide : (1 : Reg) ≠ 0), if_pos rfl]
  exact ⟨(kept 2 (by decide) (by decide)).trans sp,
    (kept 9 (by decide) (by decide)).trans digest,
    (kept 18 (by decide) (by decide)).trans selector,
    (kept 10 (by decide) (by decide)).trans destination,
    (kept 11 (by decide) (by decide)).trans source,
    (kept 12 (by decide) (by decide)).trans length,ra⟩

theorem copy_memory_live (linked : LinkedImage) (s : CPU) (a : Addr)
    (separate : ∀ write ∈ prefixWrites s, ¬writesAddress a write) :
    (copyEntered linked s).mem.read8 a = s.mem.read8 a := by
  have same (t : CPU) : (enteredState linked .copy t).mem = t.mem := rfl
  rw [copyEntered,same]
  unfold Arm64.Memory.read8 prefixState
  rw [local_frame]
  rwa [prefix_trace]

end Discv5.Hash.RISCV64
