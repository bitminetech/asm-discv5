import ImportedProofs.Discv5SendWhoareyouARM64.LocalAccess

import Proofs.AES128CTR.ARM64PlatformFrame

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction local_cases extraScalar)

private theorem writable_ne_executable {m : Memory} {base p : Address} {n : Nat}
    (write : m.canWrite base n = true) (exec : (m.perm p).x = true)
    (i : Nat) (hi : i < n) : p ≠ base + BitVec.ofNat 64 i := by
  intro hit
  have grant := (allPerm_true_iff m (fun q => q.w && !q.x) base n).mp write i hi
  rw [← hit, exec] at grant
  simp at grant

private theorem writeSized_frame (m : Memory) (sz : MemWidth) (base p : Address) (v : BitVec 64)
    (write : m.canWrite base sz.bytes = true) (exec : (m.perm p).x = true) :
    (m.writeSized sz base v).cells p = m.cells p := by
  have dist : sz.bytes ≤ (p - base).toNat := by
    by_contra h
    have fit : (p - base).toNat < sz.bytes := by omega
    exact writable_ne_executable write exec _ fit (address_reconstruct base p).symm
  cases sz with
  | B8 =>
    exact cells_write8_outside _ _ _ _ (by simpa using writable_ne_executable write exec 0 (by decide))
  | H16 =>
    have n0 : p ≠ base := by simpa using writable_ne_executable write exec 0 (by decide)
    have n1 : p ≠ base + 1#64 := by simpa using writable_ne_executable write exec 1 (by decide)
    simp [Memory.writeSized, Memory.write16, n0, n1]
  | W32 => exact write32_cells_outside _ _ _ _ dist
  | X64 => exact write64_cells_outside _ _ _ _ dist

private theorem write_frame_guard (m : Memory) (sz : MemWidth) (base p : Address) (v : BitVec 64)
    (write : ¬(!m.canWrite base sz.bytes) = true) (exec : (m.perm p).x = true) :
    (m.writeSized sz base v).cells p = m.cells p :=
  writeSized_frame m sz base p v (by simpa using write) exec

private theorem pair_frame (m : Memory) (sz : MemWidth) (a b p : Address) (v w : BitVec 64)
    (grants : ¬(!(m.canWrite a sz.bytes && m.canWrite b sz.bytes)) = true)
    (x : (m.perm p).x = true) : ((m.writeSized sz a v).writeSized sz b w).cells p = m.cells p := by
  have h : m.canWrite a sz.bytes = true ∧ m.canWrite b sz.bytes = true := by simpa using grants
  have same := writeSized_frame m sz a p v h.1 x
  have x' : ((m.writeSized sz a v).perm p).x = true := by
    simpa [Memory.perm, Memory.rawPerm, Memory.isLazyFree, same] using x
  exact (writeSized_frame _ sz b p w (by simpa using h.2) x').trans same

private theorem mem_writeReg64 (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by cases r <;> simp [State.writeReg64]

private theorem mem_writeReg (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by cases w <;> exact mem_writeReg64 _ _ _

private theorem mem_setPC (s : State) (p : Address) : (s.setPC p).mem = s.mem := rfl
private theorem mem_advancePC (s : State) : s.advancePC.mem = s.mem := rfl
private theorem mem_setPState (s : State) (p : PState) : (s.setPState p).mem = s.mem := rfl
private theorem mem_setStatus (s : State) (p : ExecStatus) : (s.setStatus p).mem = s.mem := rfl

set_option linter.unusedSimpArgs false

private theorem permitted_frame (op : Instr) (allowed : permittedInstruction op = true) (s : State)
    (p : Address) (x : (s.mem.perm p).x = true) : (execute op s).mem.cells p = s.mem.cells p := by
  cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
  case str size rt mode =>
    simp only [execute, execInstWithSvc, execStr]
    repeat' split
    all_goals first | rfl | exact write_frame_guard _ _ _ _ _ ‹_› x
  case stp width rt1 rt2 mode =>
    simp only [execute, execInstWithSvc, execStp]
    repeat' split
    all_goals first | rfl | exact pair_frame _ _ _ _ _ _ _ ‹_› x
  all_goals
    simp only [execute, execInstWithSvc, execLdr, execLdp, execAddSubImm, execLogicalImm,
      execMoveWide, execBitfield, execLogicalShift, execAddSubShift, execAddSubExt, execDataProc1]
  all_goals
    repeat' first | simp only [mem_writeReg, mem_writeReg64, mem_advancePC, mem_setPC, mem_setPState, mem_setStatus] | split

theorem executable_frame {op : Instr} (allowed : LinkedOperation op) (s : State)
    (p : Address) (x : (s.mem.perm p).x = true) : (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | call => rfl
  | localStep admitted =>
    rcases local_cases admitted with h | h
    · exact permitted_frame op h s p x
    · cases op <;> simp only [extraScalar, Bool.false_eq_true] at h
      all_goals
        simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
      all_goals
        repeat' first | simp only [mem_writeReg, mem_writeReg64, mem_advancePC, mem_setPC, mem_setPState, mem_setStatus] | split

theorem executable_word_frame {op : Instr} (allowed : LinkedOperation op) (s : State)
    (pc : Address) (code : s.mem.canExec pc 4 = true) :
    (execute op s).mem.canExec pc 4 = true ∧ (execute op s).mem.read32 pc = s.mem.read32 pc := by
  have same (j : Nat) (fit : j < 4) :
      (execute op s).mem.cells (pc + BitVec.ofNat 64 j) = s.mem.cells (pc + BitVec.ofNat 64 j) :=
    executable_frame allowed s _ ((allPerm_true_iff s.mem (·.x) pc 4).mp code j fit)
  exact ⟨(canExec_cells_eq _ _ _ _ same).trans code, Discv5.ENREndpoint.ARM64.read32_same pc same⟩

def ExecutableStable (s t : State) : Prop :=
  ∀ p, (s.mem.perm p).x = true → t.mem.cells p = s.mem.cells p

theorem ExecutableStable.refl (s : State) : ExecutableStable s s := fun _ _ => rfl

theorem ExecutableStable.trans {s t u : State} (left : ExecutableStable s t) (right : ExecutableStable t u) :
    ExecutableStable s u := by
  intro p x
  have cell := left p x
  have current : (t.mem.perm p).x = true := by
    simpa [Memory.perm, Memory.rawPerm, Memory.isLazyFree, cell] using x
  exact (right p current).trans cell

theorem ExecutableStable.word {s t : State} (frame : ExecutableStable s t)
    (pc : Address) (code : s.mem.canExec pc 4 = true) :
    t.mem.canExec pc 4 = true ∧ t.mem.read32 pc = s.mem.read32 pc := by
  have same (j : Nat) (fit : j < 4) :
      t.mem.cells (pc + BitVec.ofNat 64 j) = s.mem.cells (pc + BitVec.ofNat 64 j) :=
    frame _ ((allPerm_true_iff s.mem (·.x) pc 4).mp code j fit)
  exact ⟨(canExec_cells_eq _ _ _ _ same).trans code, Discv5.ENREndpoint.ARM64.read32_same pc same⟩

open Crypto.AES128CTR.ARM64
open Crypto.Poly1305.ARM64 (call_state)

def keepsPlatform (op : Instr) : Bool :=
  match op with
  | .bl _ => true
  | _ => preservesRegisters platformReserved op

theorem opcode_platform {op : Instr} (s : State) (checked : keepsPlatform op = true) :
    RegisterFrame platformReserved s (execute op s) := by
  cases op <;> simp only [keepsPlatform] at checked
  all_goals try exact instruction_register_frame _ s _ checked
  rw [call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r kept
  have eq : r = 18#5 := by
    apply BitVec.eq_of_toNat_eq
    simpa [platformReserved, beq_iff_eq] using kept
  subst r
  rfl

structure NativeFrame (s t : State) : Prop where
  code : ExecutableStable s t
  platform : RegisterFrame platformReserved s t

theorem NativeFrame.refl (s : State) : NativeFrame s s :=
  ⟨ExecutableStable.refl s, RegisterFrame.refl _ s⟩

theorem NativeFrame.trans {s t u : State} (left : NativeFrame s t) (right : NativeFrame t u) :
    NativeFrame s u := ⟨left.code.trans right.code, left.platform.trans right.platform⟩

end Discv5.SendWhoareyou.ARM64
