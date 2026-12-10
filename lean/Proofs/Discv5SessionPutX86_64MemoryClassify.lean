import Proofs.Discv5SessionPutX86_64MemoryForms
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

inductive MemoryForm : Instr → Prop where
  | noWrite {i} (h : NoWrite i) : MemoryForm i
  | push (r : GPR) (n : Nat) : MemoryForm ⟨.push .q (.reg r), n⟩
  | call (delta : Address) (n : Nat) : MemoryForm ⟨.call (.rel delta), n⟩
  | store (ea : Ea) (src : GPR) (n : Nat) (unlocked : ea.lock = false) :
      MemoryForm ⟨.mov .q (.mem ea) (.reg src), n⟩
  | storeImm (ea : Ea) (v : Address) (n : Nat) (unlocked : ea.lock = false) :
      MemoryForm ⟨.mov .q (.mem ea) (.imm v), n⟩
  | copy : MemoryForm Discv5.Copy.X86_64.copyBytes

theorem own_memory_form {i : Instr} (member : i ∈ instructions) : MemoryForm i := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false,
    Discv5.Copy.X86_64.loadCounter, Discv5.Copy.X86_64.copyBytes,
    Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals solve
    | apply MemoryForm.noWrite; apply NoWrite.plain; constructor
    | apply MemoryForm.noWrite; apply NoWrite.unary
    | apply MemoryForm.noWrite; apply NoWrite.conditionalMove
    | apply MemoryForm.noWrite; apply NoWrite.compareWord
    | apply MemoryForm.noWrite; apply NoWrite.xorOctet
    | apply MemoryForm.noWrite; apply NoWrite.setCondition
    | apply MemoryForm.noWrite; apply NoWrite.pop
    | apply MemoryForm.push
    | apply MemoryForm.call
    | apply MemoryForm.store; rfl
    | apply MemoryForm.storeImm; rfl
    | exact MemoryForm.copy

theorem find_memory_form {i : Instr} (member : i ∈ Discv5.SessionFind.X86_64.instructions) : MemoryForm i := by
  simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false,
    Discv5.Copy.X86_64.loadCounter, Discv5.Copy.X86_64.copyBytes,
    Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals solve
    | apply MemoryForm.noWrite; apply NoWrite.plain; constructor
    | apply MemoryForm.noWrite; apply NoWrite.unary
    | apply MemoryForm.noWrite; apply NoWrite.conditionalMove
    | apply MemoryForm.noWrite; apply NoWrite.compareWord
    | apply MemoryForm.noWrite; apply NoWrite.xorOctet
    | apply MemoryForm.noWrite; apply NoWrite.setCondition
    | apply MemoryForm.noWrite; apply NoWrite.pop
    | apply MemoryForm.push
    | apply MemoryForm.call
    | apply MemoryForm.store; rfl
    | apply MemoryForm.storeImm; rfl
    | exact MemoryForm.copy

theorem equal_memory_form {i : Instr} (member : i ∈ Discv5.Model.ByteEqual.X86_64.instructions) : MemoryForm i := by
  simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false,
    Discv5.Copy.X86_64.loadCounter, Discv5.Copy.X86_64.copyBytes,
    Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals solve
    | apply MemoryForm.noWrite; apply NoWrite.plain; constructor
    | apply MemoryForm.noWrite; apply NoWrite.unary
    | apply MemoryForm.noWrite; apply NoWrite.conditionalMove
    | apply MemoryForm.noWrite; apply NoWrite.compareWord
    | apply MemoryForm.noWrite; apply NoWrite.xorOctet
    | apply MemoryForm.noWrite; apply NoWrite.setCondition
    | apply MemoryForm.noWrite; apply NoWrite.pop
    | apply MemoryForm.push
    | apply MemoryForm.call
    | apply MemoryForm.store; rfl
    | apply MemoryForm.storeImm; rfl
    | exact MemoryForm.copy

theorem copy_memory_form {i : Instr} (member : i ∈ Discv5.Copy.X86_64.instructions) : MemoryForm i := by
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false,
    Discv5.Copy.X86_64.loadCounter, Discv5.Copy.X86_64.copyBytes,
    Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals solve
    | apply MemoryForm.noWrite; apply NoWrite.plain; constructor
    | apply MemoryForm.noWrite; apply NoWrite.unary
    | apply MemoryForm.noWrite; apply NoWrite.conditionalMove
    | apply MemoryForm.noWrite; apply NoWrite.compareWord
    | apply MemoryForm.noWrite; apply NoWrite.xorOctet
    | apply MemoryForm.noWrite; apply NoWrite.setCondition
    | apply MemoryForm.noWrite; apply NoWrite.pop
    | apply MemoryForm.push
    | apply MemoryForm.call
    | apply MemoryForm.store; rfl
    | apply MemoryForm.storeImm; rfl
    | exact MemoryForm.copy

theorem classified_memory_form {i : Instr} (member : Classified i) : MemoryForm i := by
  rcases member with a | b | c | d
  · exact own_memory_form a
  · exact find_memory_form b
  · exact equal_memory_form c
  · exact copy_memory_form d

end Discv5.SessionPut.X86_64
