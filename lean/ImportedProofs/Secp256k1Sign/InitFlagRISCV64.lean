import ImportedProofs.Secp256k1Sign.InitCapRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 36000
set_option maxHeartbeats 3600000

def runOps (s : CPU) (ops : List Crypto.AES128CTR.RISCV64.Op) := ops.foldl (fun t i => i.step t) s

theorem run_prefix (s : CPU) (ops : List Instruction) (tail : List Crypto.AES128CTR.RISCV64.Op) :
    runOps s (ops.map ordinary ++ tail) = runOps (evalOps s ops) tail := by
  simp only [runOps,evalOps,List.foldl_append,List.foldl_map]
  rfl

theorem flag_effect (s : CPU) (v : Addr) (h : s.mem.read64 (s.reg 9 + 144) = v) :
    let t := runOps s flagOps
    t.pc = s.pc + 18 ∧ t.mem = s.mem.write64 (s.reg 7 + 32) (flag v) ∧
    t.reg 10 = s.reg 18 ∧ t.reg 11 = s.reg 9 + 40 ∧
    ∀ r, r ≠ 5 → r ≠ 10 → r ≠ 11 → t.reg r = s.reg r := by
  have nonzero : (if 0 < v.toNat then 1#64 else 0#64) = flag v := by
    rw [flag]
    split <;> split <;> first | rfl | bv_omega
  simp (config := {decide := true}) [CPU.reg] at h
  change (let t := ((⟨.addi 11 9 40,4⟩ : Instruction).step
      ((⟨.add 10 0 18,2⟩ : Instruction).step
        ((⟨.store .double 5 7 32,4⟩ : Instruction).step
          (Crypto.Poly1305.RISCV64.Op.step (.sltu 5 0 5)
            ((⟨.load .double 5 9 144,4⟩ : Instruction).step s)))))
    t.pc = s.pc + 18 ∧ t.mem = s.mem.write64 (s.reg 7 + 32) (flag v) ∧
    t.reg 10 = s.reg 18 ∧ t.reg 11 = s.reg 9 + 40 ∧
    ∀ r, r ≠ 5 → r ≠ 10 → r ≠ 11 → t.reg r = s.reg r)
  simp (config := {decide := true}) [Instruction.step,Crypto.Poly1305.RISCV64.Op.step,CPU.advance,
    CPU.put,CPU.reg,CPU.write,Width.load,Width.store,BitVec.add_assoc,h,nonzero]
  intro r hr hs ht
  have a : 5 ≠ r.toNat := fun eq => hr (BitVec.eq_of_toNat_eq eq.symm)
  have b : 10 ≠ r.toNat := fun eq => hs (BitVec.eq_of_toNat_eq eq.symm)
  have d : 11 ≠ r.toNat := fun eq => ht (BitVec.eq_of_toNat_eq eq.symm)
  simp [a,b,d]

end Discv5.Init.RISCV64
