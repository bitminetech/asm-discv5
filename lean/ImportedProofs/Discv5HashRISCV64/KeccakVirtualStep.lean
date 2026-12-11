import ImportedProofs.Discv5ReseedRISCV64.UserStep
import Models.RISCV64SailDecodeKeccak
import Proofs.Keccak256.RISCV64Execution

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem sameVirtualRegisters {layout : TranslatedMemory} {m out : RegisterMachine} {s expected : CPU}
    {width : Nat} {ast : instruction} (view : VirtualState layout m s) (same : expected.mem = s.mem)
    (ran : (retireScalar width ast).run m = .ok true out)
    (regs : RegistersAgree out expected) (mem : out.mem = m.mem)
    (system : SystemRegistersAgree m out) (effects : NativeEffects m out) : VirtualRetires layout m width ast expected := by
  refine ⟨out, ran, ⟨regs, ?_⟩, system, RAMFrame.same mem, effects⟩
  intro q known
  rw [mem, same]
  exact view.ram q known

def validVirtualOp : Crypto.Keccak256.RISCV64.Op → Bool
  | .core (.scalar i) => validOperands i.op
  | _ => true

theorem virtualKeccakProjected {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {ast : instruction} {op : Crypto.Keccak256.RISCV64.Op}
    (view : VirtualState layout m s)
    (projection : keccakInstruction (op.width, ast) = some op)
    (valid : validVirtualOp op = true) (even : s.pc.toNat % 2 = 0)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.observations s, a.isData = true → a.permitted s.mem = true) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize width : op.width = n at projection ⊢
  unfold keccakInstruction at projection
  split at projection
  case h_1 =>
    rename_i imm src dst isAst
    change ast = .ITYPE (imm, src, dst, .XORI) at isAst
    subst ast
    obtain rfl := Option.some.inj projection
    cases src with
    | Regidx x =>
      cases dst with
      | Regidx d =>
        subst n
        obtain ⟨out, ran, regs, mem, sys, effects⟩ :=
          retireGprEffects m s view.regs 4 (.ITYPE (imm, .Regidx x, .Regidx d, .XORI)) d _
            (run_ITYPE _ s (view.regs.next _) d x imm .XORI)
        exact sameVirtualRegisters view rfl ran regs mem sys effects
  case h_2 =>
    rename_i right left dst isAst
    change ast = .RTYPE (right, left, dst, .SUB) at isAst
    subst ast
    obtain rfl := Option.some.inj projection
    cases right with
    | Regidx y =>
      cases left with
      | Regidx x =>
        cases dst with
        | Regidx d =>
          subst n
          obtain ⟨out, ran, regs, mem, sys, effects⟩ :=
            retireGprEffects m s view.regs 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SUB)) d _
              (run_RTYPE _ s (view.regs.next _) d x y .SUB)
          exact sameVirtualRegisters view rfl ran regs mem sys effects
  case h_3 =>
    cases eq : scalarOp ast with
    | none => simp [shaInstruction, eq] at projection
    | some o =>
      have same : Crypto.Keccak256.RISCV64.Op.core (.scalar ⟨o, n⟩) = op := by
        simpa [shaInstruction, eq] using projection
      subst op
      have validOp : validOperands o = true := valid
      apply projectedVirtual view eq validOp even profile data
      intro a member
      apply permissions a (List.mem_cons_of_mem _ member)
      cases a with
      | read | write => rfl
      | fetch => cases o <;> simp [Crypto.RISCV64.Op.accesses] at member

end Discv5.Hash.RISCV64
