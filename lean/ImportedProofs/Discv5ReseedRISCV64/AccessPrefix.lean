import ImportedProofs.Discv5ReseedRISCV64.AccessPlan

namespace Discv5.Reseed.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

attribute [local irreducible] saveOps headerOps keyOps copyArgs

theorem header_registers (s : CPU) (i : Reg) : (run headerOps s).reg i =
    ((s.put 9 (s.reg 10)).put 5 64#64).reg i := by
  have same := congrArg (fun t : CPU => t.reg i) (header_effect s)
  exact same

set_option linter.unusedSimpArgs false in
theorem prefix_trace (s : CPU) :
    dataTrace (prefixSites.filterMap projectedInstruction) s = prefixData s := by
  rw [prefix_opcodes]
  let saved := run saveOps s
  let header := run headerOps saved
  have s2 := congrArg (fun t : CPU => t.reg 2) (save_effect s)
  have s10 := congrArg (fun t : CPU => t.reg 10) (save_effect s)
  have sp : saved.reg 2 = frame s := by
    refine s2.trans ?_
    change (s.put 2 (frame s)).reg 2 = _
    simp (config := {decide := true}) only [reg_put, if_false, if_true]
  have savedKey : saved.reg 10 = s.reg 10 := by
    refine s10.trans ?_
    change (s.put 2 (frame s)).reg 10 = _
    simp (config := {decide := true}) only [reg_put, if_false]
  have sp' : header.reg 2 = frame s := by
    change (run headerOps saved).reg 2 = _
    rw [header_registers]
    simp (config := {decide := true}) only [reg_put, if_true, if_false, sp]
  have keyBase : header.reg 9 = s.reg 10 := by
    change (run headerOps saved).reg 9 = _
    rw [header_registers]
    simp (config := {decide := true}) only [reg_put, if_true, if_false]
    exact savedKey
  rw [dataTrace_append (saveOps ++ headerOps ++ keyOps) copyArgs,
    dataTrace_append (saveOps ++ headerOps) keyOps, dataTrace_append saveOps headerOps,
    (arguments_trace _).1, List.append_nil, run_append, save_trace, header_trace, key_trace]
  change _ ++ [Access.write (saved.reg 2 + 112#64) .double,
    Access.write (saved.reg 2 + 120#64) .double, Access.write (saved.reg 2 + 128#64) .double] ++
    [0,8,16,24].flatMap (keyAccess (header.reg 2) (header.reg 9)) = _
  rw [sp, sp', keyBase]
  rfl

end Discv5.Reseed.RISCV64
