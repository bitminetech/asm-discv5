import ImportedProofs.Secp256k1Sign.InitSegmentsRISCV64
import ImportedProofs.Secp256k1Sign.InitCapEventsRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.RISCV64 (ordinary StepOp Follows AccessReady projectAt expectedAt execute)
open Discv5.Reseed.RISCV64 (step_preserves_permission)

set_option maxRecDepth 54000
set_option maxHeartbeats 6000000

variable {l : LinkLayout} {base : Addr} {s : CPU}

def capSteps (k : Nat) (src bound dst : Addr) (move : Bool) : List (Nat × StepOp) :=
  [(k,ordinary ⟨.load .double 5 9 src,4⟩),
   (k+4,ordinary ⟨.addi 6 0 bound,4⟩),
   (k+8,ordinary ⟨.branch .geu 6 5 6,4⟩)] ++
   (if move then [(k+12,ordinary ⟨.add 5 0 6,2⟩)] else []) ++
   [(k+14,ordinary ⟨.store .double 5 7 dst,4⟩)]

theorem read_ready (s : CPU) (src : Addr)
    (permit : (Access.read (s.reg 9 + src) .double).permitted s.mem = true) :
    AccessReady s (ordinary ⟨.load .double 5 9 src,4⟩) :=
  Or.inr ⟨[Access.read (s.reg 9 + src) .double],rfl,by simpa only [List.mem_singleton,forall_eq] using permit⟩

theorem store_ready (s : CPU) (dst : Addr)
    (permit : (Access.write (s.reg 7 + dst) .double).permitted s.mem = true) :
    AccessReady s (ordinary ⟨.store .double 5 7 dst,4⟩) :=
  Or.inr ⟨[Access.write (s.reg 7 + dst) .double],rfl,by simpa only [List.mem_singleton,forall_eq] using permit⟩

theorem cap_follows (k : Nat) (src bound dst v : Addr)
    (start : s.pc = base + BitVec.ofNat 64 k)
    (read : s.mem.read64 (s.reg 9 + src) = v)
    (load : (Access.read (s.reg 9 + src) .double).permitted s.mem = true)
    (store : (Access.write (s.reg 7 + dst) .double).permitted s.mem = true) :
    Follows base (capSteps k src bound dst (decide (bound < v))) s := by
  have ult : bound.ult v = decide (bound < v) := by simp [BitVec.ult];rfl
  have addr : s.pc + 4 = base + BitVec.ofNat 64 (k+4) := by rw [start,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have next : s.pc + 4 + 4 = base + BitVec.ofNat 64 (k+8) := by simp [start,BitVec.add_assoc,BitVec.ofNat_add]
  simp (config := {decide := true}) [CPU.reg] at read store
  by_cases move : bound < v
  · simp only [capSteps,decide_eq_true move,if_true,List.cons_append,List.nil_append]
    refine ⟨start,read_ready _ _ load,addr,Or.inl rfl,next,Or.inl rfl,?_,Or.inl rfl,?_,store_ready _ _ ?_,trivial⟩
    all_goals
      simp (config := {decide := true}) [ordinary,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,
        Width.load,Branch.taken,BitVec.add_assoc,BitVec.ofNat_add,read,ult,move,start] <;> exact store
  · simp only [capSteps,decide_eq_false move,Bool.false_eq_true,if_false,List.cons_append,List.nil_append]
    refine ⟨start,read_ready _ _ load,addr,Or.inl rfl,next,Or.inl rfl,?_,store_ready _ _ ?_,trivial⟩
    all_goals simp (config := {decide := true}) [ordinary,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,
      Width.load,Branch.taken,BitVec.add_assoc,BitVec.ofNat_add,read,ult,move,start] <;> exact store

end Discv5.Init.RISCV64
