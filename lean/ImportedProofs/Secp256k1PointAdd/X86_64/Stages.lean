import ImportedProofs.Secp256k1PointAdd.X86_64.Code

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

def frameAddress (dst : GPR) (slot : Slot) : Instr :=
  ⟨.lea .q dst {base := some .rsp, disp := BitVec.ofNat 64 slot.offset},
    if slot.offset = 0 then 4 else if slot.offset < 128 then 5 else 8⟩

def operandAddress (dst : GPR) : Operand → Instr
  | .localSlot slot => frameAddress dst slot
  | .b3 => move dst .r14

def arguments (stage : Stage) : List Instr :=
  [frameAddress .rdi stage.result, operandAddress .rsi stage.left,
   operandAddress .rdx stage.right, move .rcx .r15]

def branch (stage : Stage) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofNat 64 (childOffset stage.operation - (offset + 5)))), 5⟩

def stageSites : List (Stage × Nat) := stages.zip (calls.map Prod.fst)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem body_stages :
    stageSites.flatMap (fun (stage, offset) => arguments stage ++ [branch stage offset]) = body := by
  decide +kernel

def operandPointer (s : Cpu) : Operand → Val
  | .localSlot slot => s.regs.get .rsp + BitVec.ofNat 64 slot.offset
  | .b3 => s.regs.get .r14

structure Prepared (stage : Stage) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 ((arguments stage).map Instr.len).sum
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 stage.result.offset
  left : t.regs.get .rsi = operandPointer s stage.left
  right : t.regs.get .rdx = operandPointer s stage.right
  modulus : t.regs.get .rcx = s.regs.get .r15
  memory : t.mem = s.mem
  retained : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem frameAddress_effect (dst : GPR) (slot : Slot) (s : Cpu) (live : s.ms = none) :
    step (frameAddress dst slot) s = {s with
      regs := s.regs.set dst (s.regs.get .rsp + BitVec.ofNat 64 slot.offset),
      rip := s.rip + BitVec.ofNat 64 (frameAddress dst slot).len} := by
  rw [frameAddress, step_lea .q dst _ live rfl]
  simp [Value.writeView_q, Ea.offset]

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem arguments_effect (stage : Stage) (s : Cpu) (live : s.ms = none) :
    Prepared stage s (execute (arguments stage) s) := by
  rcases stage with ⟨_, _, left, right⟩
  cases left <;> cases right <;>
    simp only [arguments, operandAddress, execute, List.foldl_cons, List.foldl_nil,
      move_effect, frameAddress_effect, live]
  all_goals constructor
  all_goals try intro r di si dx cx
  all_goals simp (config := {decide := true}) [arguments, operandAddress, operandPointer,
    live, move, frameAddress, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, BitVec.ofNat_add, Ne.symm, *]

end Discv5.Imported.Secp256k1PointAdd.X86_64
