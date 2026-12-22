import ImportedProofs.Secp256k1Sign.StepSizeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def finishSimple (t : Tag) : Instruction :=
  ⟨.jump (BitVec.ofNat 64 (348 - fieldOffset t)),2⟩

theorem finish_simple (l : LinkLayout) (t : Tag) (simple : t = .lookup ∨ t = .opened) :
    let code := ((sites l).drop (tagIndex t+4)).take 1
    code.map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [(fieldOffset t,some (ordinary (finishSimple t)))] := by
  rcases simple with rfl | rfl <;> cases l <;> decide +kernel

def simpleCode (t : Tag) (n : Nat) :=
  (minimumCode t).map ordinary ++ if n < t.minimum then [] else [ordinary (finishSimple t)]

theorem simple_effect (s : CPU) (base : Word) (t : Tag) (simple : t = .lookup ∨ t = .opened)
    (pc : s.pc = base + BitVec.ofNat 64 (bodyOffset (some t))) :
    let u := execute (simpleCode t (s.reg 6).toNat) s
    u.pc = base + (if (s.reg 6).toNat < t.minimum then 530 else 348) ∧
    u.reg 10 = s.reg 10 ∧ Kept s u := by
  obtain ⟨ip,_,err,k⟩ := minimum_effect s base t pc
  rw [simpleCode,run_append]
  split
  next bad =>
    rw [if_pos bad] at ip
    exact ⟨ip,err,k⟩
  next enough =>
    rw [if_neg enough] at ip
    refine ⟨?_,err,k.memory,k.stack,k.node,k.args⟩
    change (execute ((minimumCode t).map ordinary) s).pc + BitVec.ofNat 64 (348 - fieldOffset t) = _
    rw [ip,BitVec.add_assoc]
    rcases simple with rfl | rfl <;> rfl

end Discv5.Step.RISCV64
