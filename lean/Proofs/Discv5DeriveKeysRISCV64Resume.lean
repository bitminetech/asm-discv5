import Proofs.Discv5DeriveKeysRISCV64Admission

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)

variable {layout : LinkLayout} {s u t : CPU} {events : List (List Crypto.RISCV64.Access)}

structure Resumed (s t : CPU) : Prop extends AfterECDH s t where
  header : Header t.mem (workspace s) 64 33
  spills : Saved s t.mem

theorem Entered.resume (e : Entered s u) (h : Layout s)
    (call : Discv5.Imported.Secp256k1ECDH.RISCV64.Call (ecdhEntry layout s u) t events (inputs s)) :
    Resumed s t := by
  obtain ⟨afterChild, kept, restore⟩ := (e.dispatch h layout).returned h call
  have point : Header u.mem (work u) 64 33 := e.metadata.initialized
  have origin : work u = workspace s := by simp only [work, workspace, e.stack]
  rw [origin] at point
  have saved : Saved s u.mem := by rw [e.memory]; exact entered_saved s
  refine ⟨afterChild, point.keep ?_, saved.keep restore⟩
  intro i
  exact kept i.val (by omega) (by omega)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem entry_platform (s : CPU) (layout : LinkLayout) (reg : Crypto.RISCV64.Reg)
    (abi : reg = 3#5 ∨ reg = 4#5) :
    (ecdhEntry layout s (entryState s)).reg reg = s.reg reg := by
  have next (u : CPU) : (ecdhEntry layout s u).reg reg = (u.put 1 (u.pc + 4#64)).reg reg := rfl
  rw [next]
  rcases abi with rfl | rfl <;>
    simp (config := {decide := true}) [entryState, prefixOps, savedRegs,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, CPU.write]

theorem resumed_platform
    (call : Discv5.Imported.Secp256k1ECDH.RISCV64.Call
      (ecdhEntry layout s (entryState s)) t events (inputs s)) (reg : Crypto.RISCV64.Reg)
    (abi : reg = 3#5 ∨ reg = 4#5) : t.reg reg = s.reg reg :=
  (call.platform reg abi).trans (entry_platform s layout reg abi)

end Discv5.DeriveKeys.RISCV64
