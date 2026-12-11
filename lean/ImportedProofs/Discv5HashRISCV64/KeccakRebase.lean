import ImportedProofs.Discv5HashRISCV64.DigestAdmission

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)

set_option maxHeartbeats 2600000
set_option maxRecDepth 1000000

def changedCell {base : Addr} (call : KeccakVirtualCall base) (a : Addr) : Prop :=
  call.memory.frame.Contains a ∨ call.memory.digest.Contains a

noncomputable def restorePermissions {base : Addr} (call : KeccakVirtualCall base) (s : CPU) : CPU := by
  classical
  exact s.write ⟨fun a => if changedCell call a then some (call.cpu.mem.rawPerm a, s.mem.read8 a)
    else call.cpu.mem.cells a⟩

theorem restored_keccak_cells {base : Addr} (call : KeccakVirtualCall base) (s : CPU) (a : Addr)
    (outside : ¬call.memory.frame.Contains a) (noDigest : ¬call.memory.digest.Contains a) :
    (restorePermissions call s).mem.cells a = call.cpu.mem.cells a := by
  classical
  simp [restorePermissions, CPU.write, changedCell, outside, noDigest]

theorem restored_keccak_permissions {base : Addr} (call : KeccakVirtualCall base) (s : CPU) :
    SamePermission call.cpu (restorePermissions call s) := by
  intro a
  classical
  by_cases h : changedCell call a
  · simp only [restorePermissions, CPU.write, Arm64.Memory.perm, if_pos h, Arm64.Memory.rawPerm]
    cases cell : call.cpu.mem.cells a with
    | none => rfl
    | some found =>
      rcases found with ⟨perm,value⟩
      cases perm <;> rfl
  · simp [restorePermissions, CPU.write, Arm64.Memory.perm, h]

theorem restored_keccak_byte {base : Addr} (call : KeccakVirtualCall base) (s : CPU)
    (frame : ∀ a, ¬call.memory.frame.Contains a → ¬call.memory.digest.Contains a →
      s.mem.read8 a = call.cpu.mem.read8 a) (a : Addr) :
    (restorePermissions call s).mem.read8 a = s.mem.read8 a := by
  classical
  by_cases h : changedCell call a
  · simp [restorePermissions, CPU.write, Arm64.Memory.read8, h]
  · have off : ¬call.memory.frame.Contains a ∧ ¬call.memory.digest.Contains a := not_or.mp h
    simpa [restorePermissions, CPU.write, Arm64.Memory.read8, h] using (frame a off.1 off.2).symm

theorem restored_keccak_view {base : Addr} {call : KeccakVirtualCall base} {s : CPU}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (view : VirtualState layout m s)
    (frame : ∀ a, ¬call.memory.frame.Contains a → ¬call.memory.digest.Contains a →
      s.mem.read8 a = call.cpu.mem.read8 a) :
    VirtualState layout m (restorePermissions call s) :=
  ⟨⟨view.regs.pc, view.regs.gprs⟩, fun a observed => (view.ram a observed).trans (restored_keccak_byte call s frame a).symm⟩

theorem restored_keccak_digest {base : Addr} {call : KeccakVirtualCall base} {s : CPU}
    (answer : KeccakVirtualResult call s)
    (frame : ∀ a, ¬call.memory.frame.Contains a → ¬call.memory.digest.Contains a →
      s.mem.read8 a = call.cpu.mem.read8 a) :
    memoryBytes32 (restorePermissions call s).mem (call.cpu.reg 11) =
      (Crypto.Reference.keccak256 call.message).2.map UInt8.toBitVec := by
  rw [← answer.digest]
  apply Vector.ext
  intro i hi
  simp only [memoryBytes32, Vector.getElem_ofFn]
  exact restored_keccak_byte call s frame _

theorem logical_keccak_view {base : Addr} (call : KeccakVirtualCall base)
    {layout : TranslatedMemory} {m : RegisterMachine} (view : VirtualState layout m call.cpu) :
    VirtualState layout m call.view :=
  ⟨⟨view.regs.pc, view.regs.gprs⟩, fun a seen => view.ram a seen⟩

end Discv5.Hash.RISCV64
