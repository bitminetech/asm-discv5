import ImportedProofs.Discv5MessageDecrypt.RISCV64.ChildPermission
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentSetupRun

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Reference (AES128Key ByteList)
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.AES128GCMAD.RISCV64 (ivBuffer inputBuffer aadBuffer outputBuffer callStack callScope)
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

structure OpenRegisters (linked : LinkedImage) (s cpu : CPU) : Prop where
  pc : cpu.pc = gcmBase linked
  link : cpu.reg 1#5 = resumePC linked .gcm
  sp : cpu.reg 2#5 = privateStack s
  key : cpu.reg 10#5 = s.reg 11#5
  nonce : cpu.reg 11#5 = s.reg 10#5 + 16#64
  sealed : cpu.reg 12#5 = (sealedBuffer s).base
  aad : cpu.reg 13#5 = s.reg 10#5 + 528#64
  message : cpu.reg 14#5 = s.reg 13#5

def gcmLoan (linked : LinkedImage) (cpu : CPU) (capacity : Nat) : BorrowScope :=
  callScope (gcmBase linked) cpu 1304 536 capacity

theorem open_register_regions {linked : LinkedImage} {s cpu : CPU} {capacity : Nat}
    (regs : OpenRegisters linked s cpu) :
    Crypto.AES128GCMAD.RISCV64.keyBuffer cpu = keyBuffer s ∧
    ivBuffer cpu = regionSlice (headerBuffer s) 16 12 ∧
    inputBuffer cpu 1304 = sealedBuffer s ∧
    aadBuffer cpu 536 = regionSlice (headerBuffer s) 528 536 ∧
    outputBuffer cpu capacity = messageBuffer s capacity ∧
    callStack cpu = regionSlice (wrapperStack s) 0 1600 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Crypto.AES128GCMAD.RISCV64.keyBuffer, keyBuffer, regs.key]; rfl
  · simp only [ivBuffer, regionSlice, headerBuffer, regs.nonce]; rfl
  · rw [inputBuffer, regs.sealed]
    rfl
  · simp only [aadBuffer, regionSlice, headerBuffer, regs.aad]; rfl
  · simp only [outputBuffer, messageBuffer, regs.message]; rfl
  · rw [callStack, regs.sp]
    exact (stack_geometry s).2.2

theorem child_scope_geometry {linked : LinkedImage} {s cpu : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (regs : OpenRegisters linked s cpu) :
    (∀ p, (gcmLoan linked cpu capacity).protected p → (parentScope linked s packet capacity).protected p) ∧
    (∀ p, (gcmLoan linked cpu capacity).exclusive p → (parentScope linked s packet capacity).exclusive p) ∧
    (∀ p, (gcmLoan linked cpu capacity).exclusive p → ¬(gcmLoan linked cpu capacity).shared p) ∧
    (callStack cpu).Disjoint (outputBuffer cpu capacity) := by
  obtain ⟨k, n, i, a, o, st⟩ := open_register_regions (capacity := capacity) regs
  have stack (p : Addr) (h : (callStack cpu).Contains p) : (wrapperStack s).Contains p := by
    exact regionSlice_inside _ 0 1600 entry.stackAccess.valid
      (by change 0 + 1600 ≤ 3024; decide) p (st ▸ h)
  have sealed (p : Addr) (h : (inputBuffer cpu 1304).Contains p) : (wrapperStack s).Contains p := by
    exact regionSlice_inside _ 1712 1304 entry.stackAccess.valid
      (by change 1712 + 1304 ≤ 3024; decide) p (show (sealedBuffer s).Contains p from i ▸ h)
  have nonce (p : Addr) (h : (ivBuffer cpu).Contains p) : (headerBuffer s).Contains p := by
    exact regionSlice_inside _ 16 12 entry.headerAccess.valid
      (by change 16 + 12 ≤ 1064; decide) p (n ▸ h)
  have aad (p : Addr) (h : (aadBuffer cpu 536).Contains p) : (headerBuffer s).Contains p := by
    exact regionSlice_inside _ 528 536 entry.headerAccess.valid
      (by change 528 + 536 ≤ 1064; decide) p (a ▸ h)
  have owned (p : Addr) (h : (gcmLoan linked cpu capacity).exclusive p) :
      (parentScope linked s packet capacity).exclusive p := by
    rcases h with hit | hit
    · exact .inl (stack p hit)
    · exact .inr (o ▸ hit)
  have individual (p : Addr) (h : (gcmLoan linked cpu capacity).shared p) :
      (parentScope linked s packet capacity).shared p ∨ (inputBuffer cpu 1304).Contains p := by
    rcases h with hk | hn | hi | ha | code
    · exact .inl (.inr (.inl (k ▸ hk)))
    · exact .inl (.inl (nonce p hn))
    · exact .inr hi
    · exact .inl (.inl (aad p ha))
    · exact .inl (.inr (.inr (.inr (.inr (.inr code)))))
  refine ⟨?_, owned, ?_, fun p hit => entry.stackMessage p ⟨stack p hit.1, o ▸ hit.2⟩⟩
  · intro p hit
    rcases hit with shared | exclusive
    · exact (individual p shared).elim Or.inl (fun h => .inr (.inl (sealed p h)))
    · exact .inr (owned p exclusive)
  · intro p exclusive shared
    rcases individual p shared with parent | scratch
    · exact entry.exclusive p (owned p exclusive) parent
    · rcases exclusive with left | right
      · have apart := regionSlices_disjoint (wrapperStack s) 0 1600 1712 1304 entry.stackAccess.valid
          (by decide : 0 + 1600 ≤ 1712) (by change 1712 + 1304 ≤ 3024; decide)
        exact apart p ⟨st ▸ left, show (sealedBuffer s).Contains p from i ▸ scratch⟩
      · exact entry.stackMessage p ⟨sealed p scratch, o ▸ right⟩

#print axioms child_scope_geometry
end Discv5.MessageDecrypt.RISCV64
