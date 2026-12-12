import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentEntryMemory
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentRestoreRun
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentStatus

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (SamePermission return_alignment)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

structure RestoredABI (initial : CPU) (out : CPU) : Prop where
  pc : out.pc = initial.reg 1#5
  sp : out.reg 2#5 = initial.reg 2#5
  saved : ∀ i < 13, out.reg savedRegisters[i]! = initial.reg savedRegisters[i]!
  reserved : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = initial.reg r

structure ReturnReady (linked : LinkedImage) (initial t : CPU) : Prop where
  pc : t.pc = wrappedAddress linked + 132#64
  sp : t.reg 2#5 = privateStack initial
  loaded : WrapperLoaded linked (wrappedAddress linked) t.mem
  executable : t.mem.canExec (wrappedAddress linked) extent = true
  permission : SamePermission initial t
  eager : ∀ p, t.mem.isLazyFree p = false
  saved : ∀ p, (saveBuffer initial).Contains p → t.mem.read8 p = (saveMemory initial).read8 p
  reserved : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = initial.reg r

private theorem restored_abi_of_values {linked : LinkedImage} {s t u : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (ready : ReturnReady linked s t)
    (sp : u.reg 2#5 = t.reg 2#5 + 1424#64)
    (regs : ∀ i < 13, u.reg savedRegisters[i]! = restoredWord t i)
    (kept : ∀ r, r ≠ (2#5 : Reg) → (∀ i < 13, r ≠ savedRegisters[i]!) → u.reg r = t.reg r) :
    RestoredABI s (finalReturn.step u) ∧ (finalReturn.step u).reg 10#5 = t.reg 10#5 := by
  have slot (i : Nat) (fit : i < 13) : restoredWord t i = s.reg savedRegisters[i]! := by
    unfold restoredWord
    rw [ready.sp]
    have known : t.mem.read64 (privateStack s + BitVec.ofNat 64 (8 * i)) =
        (saveMemory s).read64 (privateStack s + BitVec.ofNat 64 (8 * i)) := by
      apply word_from_bytes
      intro j small
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← (stack_geometry s).1]
      exact ready.saved _ (caller_region_contains_offset _ (save_buffer_valid entry) _ (by change 8 * i + j < 104; omega))
    exact known.trans (writeWords_word _ _ _ 13 i fit (by decide))
  have saved (i : Nat) (inside : i < 13) : u.reg savedRegisters[i]! = s.reg savedRegisters[i]! :=
    (regs i inside).trans (slot i inside)
  have r1 : u.reg 1#5 = s.reg 1#5 := saved 0 (by decide)
  have restoreSP : u.reg 2#5 = s.reg 2#5 := by
    change u.reg 2#5 = t.reg 2#5 + 1424#64 at sp
    rw [sp, ready.sp, privateStack]
    bv_omega
  have other (r : Reg) (rr : r = 3#5 ∨ r = 4#5 ∨ r = 10#5) : u.reg r = t.reg r := by
    have apart : ∀ i < 13, r ≠ savedRegisters[i]! := by
      intro i hi
      rcases rr with rfl | rfl | rfl <;> interval_cases i <;> decide +kernel
    exact kept r (by rcases rr with rfl | rfl | rfl <;> decide) apart
  refine ⟨⟨?_, restoreSP, saved, ?_⟩, other 10#5 (.inr (.inr rfl))⟩
  · change u.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [r1]
    exact return_alignment _ entry.linkAligned
  · exact fun r h => (other r (h.elim Or.inl (Or.inr ∘ Or.inl))).trans (ready.reserved r h)

private theorem final_return_from_memory {linked : LinkedImage} {t u : CPU}
    (atReturn : u.pc = wrappedAddress linked + 162#64) (mem : u.mem = t.mem)
    (loaded : WrapperLoaded linked (wrappedAddress linked) t.mem)
    (executable : t.mem.canExec (wrappedAddress linked) extent = true) :
    LogicalLocalPath linked (wrappedAddress linked) u [finalReturnSite linked] (finalReturn.step u) := by
  apply final_return_executed atReturn
  · rw [mem]
    exact loaded
  · rw [mem]
    exact executable

theorem return_abi {linked : LinkedImage} {s t : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (ready : ReturnReady linked s t) :
    ∃ mid out, LogicalLocalPath linked (wrappedAddress linked) t (restore linked) mid ∧
      LogicalLocalPath linked (wrappedAddress linked) mid [finalReturnSite linked] out ∧
      RestoredABI s out ∧ out.reg 10#5 = t.reg 10#5 ∧ out.mem = t.mem := by
  have initial := readable_slice entry.stackAccess.toReadable 1600 104 (by change 1600 + 104 ≤ 3024; decide)
  have canRead := eager_readable ready.permission ready.eager initial
  have aligned : (t.reg 2#5).toNat % 8 = 0 := by
    rw [ready.sp]
    have h := private_stack_aligned entry
    omega
  obtain ⟨run,pc⟩ := restore_executed ready.pc ready.loaded ready.executable ready.sp aligned canRead
  let u := restoredState linked t
  obtain ⟨_, mem, sp, regs, kept⟩ := restoration_fields linked t
  have same : u.mem = t.mem := mem
  have ending := final_return_from_memory (t := t) (u := u) pc same ready.loaded ready.executable
  obtain ⟨abi, status⟩ := restored_abi_of_values entry ready (u := u) sp regs kept
  exact ⟨u, finalReturn.step u, run, ending, abi, status, mem⟩

#print axioms return_abi
end Discv5.MessageDecrypt.RISCV64
