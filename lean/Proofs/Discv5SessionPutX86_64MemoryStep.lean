import Proofs.Discv5SessionPutX86_64MemoryClassify
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem store_imm_step (s : Cpu) (len : Nat) (ea : Ea) (value : Address)
    (live : s.ms = none) (unlocked : ea.lock = false) :
    step ⟨.mov .q (.mem ea) (.imm value), len⟩ s =
      {s with
        mem := s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) value
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, unlocked, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc, Size.mask]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

theorem memory_step_frame {s : Cpu} {i : Instr} (shape : MemoryForm i)
    (live : s.ms = none) (clear : s.flags.df = false) (q : Address)
    (away : ∀ p n, (observe s i).write = some (p, n) → ∀ j < n,
      q ≠ p + BitVec.ofNat 64 j) : (step i s).mem.read q = s.mem.read q := by
  cases shape with
  | noWrite h => rw [h.memEffect]
  | push r n =>
    rw [Discv5.Bucket.X86_64.push_effect s r n live]
    change (s.mem.writeSize .q (s.regs.rsp - 8#64) (s.regs.get r)).read q = s.mem.read q
    apply Discv5.Bucket.X86_64.writeN_outside
    exact away _ _ rfl
  | call d n =>
    by_cases can : canonical (s.rip + BitVec.ofNat 64 n + d) = true
    · rw [step_call_rel d live can]
      change (s.mem.writeSize .q (s.regs.rsp - 8#64) _).read q = s.mem.read q
      apply Discv5.Bucket.X86_64.writeN_outside
      exact away _ _ rfl
    · simp [step, Cpu.stopped, live, can, Cpu.halt]
  | store ea src n unlocked =>
    rw [step_mov_mem_reg .q ea src live unlocked]
    change (s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) _).read q = _
    apply Discv5.Bucket.X86_64.writeN_outside
    exact away _ _ rfl
  | storeImm ea v n unlocked =>
    rw [store_imm_step s n ea v live unlocked]
    change (s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) _).read q = _
    apply Discv5.Bucket.X86_64.writeN_outside
    exact away _ _ rfl
  | copy =>
    by_cases zero : s.regs.rcx = 0
    · rw [Discv5.Copy.X86_64.iterationExit s live zero]
    · rw [Discv5.Copy.X86_64.iteration s live clear zero]
      apply Mem.read_write_ne
      have diff : s.regs.rcx ≠ 0#64 := zero
      have different := away s.regs.rdi 1 (by simp [observe, Discv5.Copy.X86_64.copyBytes, diff]) 0 (by decide)
      simpa using different

end Discv5.SessionPut.X86_64
