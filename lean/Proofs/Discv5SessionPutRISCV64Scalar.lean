import Proofs.Discv5SessionPutRISCV64Prologue

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.SessionFind.RISCV64 (executeScalar volatile)
open Discv5.Bucket.RISCV64 (Placement add_immediate)

def writeAdvance (base : Address) (i j : Index) (s : Machine)
    (dst : Register) (value : RegisterType dst) : Machine :=
  put (put (prepared base i s) dst value) .PC (sitePC base j)

theorem fall_site {base : Address} {i j : Index}
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    fall base i = sitePC base j := by
  unfold fall sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, successor]

theorem Cursor.writeAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (dst : Register) (v : RegisterType dst) (clobbered : volatile dst = true)
    (isNotPC : dst ≠ .nextPC)
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (put (prepared base i s) dst v))
    (commutes : PatchCommuting (executeScalar (siteAt i).scalar))
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    PatchSegment p initial base s [observed s (sitePC base i) (siteAt i)] (writeAdvance base i j s dst v) ∧
      Cursor p initial base j (writeAdvance base i j s dst v) := by
  have next : (put (prepared base i s) dst v).regs.get? .nextPC = some (sitePC base j) := by
    rw [read_put_other _ _ _ _ (Ne.symm isNotPC)]
    unfold prepared
    rw [read_put, fall_site successor]
  exact c.advancePatch entry effect (fun phys value _ => patch_execution commutes effect phys value)
    next (c.preparedFrame.put dst v clobbered)

theorem Cursor.addAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (dst : Register) (v : RegisterType dst) (clobbered : volatile dst = true) (isNotPC : dst ≠ .nextPC)
    (src reg : regidx) (val : Address) (imm : BitVec 12)
    (known : (rX_bits src).run (prepared base i s) = .ok val (prepared base i s))
    (written : (wX_bits reg (val + imm.signExtend 64)).run (prepared base i s) =
      .ok () (put (prepared base i s) dst v))
    (opcode : (siteAt i).scalar = .ITYPE (imm, src, reg, .ADDI))
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    PatchSegment p initial base s [observed s (sitePC base i) (siteAt i)] (writeAdvance base i j s dst v) ∧
      Cursor p initial base j (writeAdvance base i j s dst v) :=
  c.writeAt entry dst v clobbered isNotPC (by rw [opcode]; exact add_immediate _ _ _ _ known written)
    (by rw [opcode]; exact commuting_immediate imm src reg .ADDI) successor

theorem Cursor.sumAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (dst : Register) (v : RegisterType dst) (clobbered : volatile dst = true) (isNotPC : dst ≠ .nextPC)
    (lhs rhs reg : regidx) (x y : Address)
    (left : (rX_bits lhs).run (prepared base i s) = .ok x (prepared base i s))
    (right : (rX_bits rhs).run (prepared base i s) = .ok y (prepared base i s))
    (written : (wX_bits reg (x + y)).run (prepared base i s) = .ok () (put (prepared base i s) dst v))
    (opcode : (siteAt i).scalar = .RTYPE (rhs, lhs, reg, .ADD))
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    PatchSegment p initial base s [observed s (sitePC base i) (siteAt i)] (writeAdvance base i j s dst v) ∧
      Cursor p initial base j (writeAdvance base i j s dst v) := by
  apply c.writeAt entry dst v clobbered isNotPC _ _ successor
  · rw [opcode]
    simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar,
      Discv5.LogDistance.RISCV64.executeScalar, execute_RTYPE, run_bind, run_pure, left, right, written]
    rfl
  · rw [opcode]
    exact commuting_register rhs lhs reg .ADD

theorem Cursor.moveAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (dst : Register) (v : RegisterType dst) (clobbered : volatile dst = true) (isNotPC : dst ≠ .nextPC)
    (src reg : regidx) (value : Address)
    (known : (rX_bits src).run (prepared base i s) = .ok value (prepared base i s))
    (written : (wX_bits reg value).run (prepared base i s) = .ok () (put (prepared base i s) dst v))
    (opcode : (siteAt i).scalar = .RTYPE (src, .Regidx 0, reg, .ADD))
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    PatchSegment p initial base s [observed s (sitePC base i) (siteAt i)] (writeAdvance base i j s dst v) ∧
      Cursor p initial base j (writeAdvance base i j s dst v) :=
  c.sumAt entry dst v clobbered isNotPC (.Regidx 0) src reg 0 value rfl known
    (by exact (congrArg (fun x => (wX_bits reg x).run (prepared base i s)) (BitVec.zero_add value)).trans written) opcode successor

end Discv5.SessionPut.RISCV64
