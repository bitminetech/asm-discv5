import Proofs.Discv5IDVerifySupplierMemory
import Proofs.Secp256k1Verify.RISCVEqual

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.Secp256k1.Verify.RISCV64
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000
attribute [local irreducible] expected reference Crypto.Secp256k1.Verify.reference
variable {base}

def Inputs (c : SailCall base) (i : Input) : Prop :=
  Reads c.cpu.mem (c.cpu.reg 10) (c.cpu.reg 11)
    (c.cpu.reg 12) i

def Answer (c : SailCall base) (i : Input) (out : Crypto.RISCV64.CPU) : Prop :=
  Writes c.cpu.mem out.mem (c.cpu.reg 13)
    (out.reg 10) i

theorem answer {c : SailCall base} {env events out i}
    (h : Inputs c i) (run : c.Execution env events out) : Answer c i out := by
  have post := run.2.2.1
  have agree : result (expected c.cpu) = reference i := by
    rw [expected]
    exact Reads.result_eq h
  exact writes agree post.status post.unchanged post.result

theorem paired (c d : SailCall base) (left : c.Environment) (right : d.Environment)
    (i j : Input) (a : Inputs c i) (b : Inputs d j) (same : PublicCall c.cpu d.cpu) :
    ∃ u v trace, c.Execution left trace u ∧ d.Execution right trace v ∧
      Answer c i u ∧ Answer d j v := by
  obtain ⟨u,v,trace,p,q⟩ := c.paired d left right same
  exact ⟨u,v,trace,p,q,answer a p,answer b q⟩

end Discv5.IDVerify.Supplier.RISCV64
