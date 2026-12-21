import ImportedProofs.Secp256k1Sign.InitClockRISCV64
import ImportedProofs.Secp256k1Sign.InitLimitInput

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 36000
set_option maxHeartbeats 4000000

def copyLimits : List Instruction :=
  [⟨.load .double 5 9 32,4⟩,⟨.store .double 5 18 104,4⟩,
   ⟨.addi 17 0 4096,2⟩,⟨.addi 17 17 (-2040),4⟩,⟨.add 7 18 17,4⟩,
   ⟨.load .double 5 9 112,4⟩,⟨.store .double 5 7 0,4⟩,
   ⟨.load .double 5 9 120,4⟩,⟨.store .double 5 7 8,4⟩]

def capOps (src bound dst : Addr) (move : Bool) : List Instruction :=
  [⟨.load .double 5 9 src,4⟩,⟨.addi 6 0 bound,4⟩,⟨.branch .geu 6 5 6,4⟩] ++
    (if move then [⟨.add 5 0 6,2⟩] else []) ++ [⟨.store .double 5 7 dst,4⟩]

def cap4 (c : Config) := decide (32#64 < c.subnet4.toBitVec)
def cap6 (c : Config) := decide (128#64 < c.subnet6.toBitVec)

def flagOps : List Crypto.AES128CTR.RISCV64.Op :=
  [ordinary ⟨.load .double 5 9 144,4⟩, .core (.sltu 5 0 5),
   ordinary ⟨.store .double 5 7 32,4⟩,ordinary ⟨.add 10 0 18,2⟩,ordinary ⟨.addi 11 9 40,4⟩]

def limitOps (a b : Bool) :=
  (copyLimits ++ capOps 128 32 16 a ++ capOps 136 128 24 b).map ordinary ++ flagOps

theorem limits_decoded (l : LinkLayout) (a b : Bool) :
    (limits l a b).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      (limitOps a b).map some := by
  cases l <;> cases a <;> cases b <;> rfl

def evalOps (s : CPU) (ops : List Instruction) := ops.foldl (fun t i => i.step t) s

theorem copy_limits (s : CPU) {c : Config} (h : LimitInput s.mem (s.reg 9) (s.reg 18) c) :
    let t := evalOps s copyLimits
    t.pc = s.pc + 34 ∧ t.mem = throughTable s.mem (s.reg 18) c ∧
    t.reg 7 = s.reg 18 + 2056 ∧
    ∀ r, r ≠ 5 → r ≠ 7 → r ≠ 17 → t.reg r = s.reg r := by
  have seq := h.config.loaded.seq
  have bucket := h.afterSeq.config.loaded.bucketLimit
  have table := h.afterBucket.config.loaded.tableLimit
  unfold throughBucket throughSeq at table
  unfold throughSeq at bucket
  simp (config := {decide := true}) [CPU.reg] at seq bucket table
  refine ⟨?_,?_,?_,?_⟩
  · change s.pc + 4 + 4 + 2 + 4 + 4 + 4 + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  · simp (config := {decide := true}) [evalOps,copyLimits,Instruction.step,CPU.advance,CPU.put,
      CPU.reg,CPU.write,Width.load,Width.store,BitVec.add_assoc,throughTable,throughBucket,throughSeq]
    rw [seq,bucket,table]
  · simp (config := {decide := true}) [evalOps,copyLimits,Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write]
  · intro r hr hs ht
    have a : 5 ≠ r.toNat := fun eq => hr (BitVec.eq_of_toNat_eq eq.symm)
    have b : 7 ≠ r.toNat := fun eq => hs (BitVec.eq_of_toNat_eq eq.symm)
    have d : 17 ≠ r.toNat := fun eq => ht (BitVec.eq_of_toNat_eq eq.symm)
    simp [evalOps,copyLimits,Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,a,b,d]

theorem cap_effect (s : CPU) (src bound dst v : Addr) (h : s.mem.read64 (s.reg 9 + src) = v) :
    let t := evalOps s (capOps src bound dst (decide (bound < v)))
    t.pc = s.pc + 18 ∧ t.mem = s.mem.write64 (s.reg 7 + dst) (clamp v bound) ∧
    ∀ r, r ≠ 5 → r ≠ 6 → t.reg r = s.reg r := by
  have ult : bound.ult v = decide (bound < v) := by simp [BitVec.ult]; rfl
  simp (config := {decide := true}) [CPU.reg] at h
  by_cases cmp : bound < v <;>
    simp (config := {decide := true}) [evalOps,capOps,Instruction.step,CPU.advance,CPU.put,CPU.reg,
      CPU.write,Width.load,Width.store,Branch.taken,BitVec.add_assoc,clamp,h,ult,cmp]
  all_goals
    intro r hr hs
    have a : 5 ≠ r.toNat := fun eq => hr (BitVec.eq_of_toNat_eq eq.symm)
    have b : 6 ≠ r.toNat := fun eq => hs (BitVec.eq_of_toNat_eq eq.symm)
    simp [a,b]

end Discv5.Init.RISCV64
