import ImportedProofs.Secp256k1Sign.StepRangeX86_64
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Discv5.Bucket.X86_64 (read_write_word read_word_unchanged writeN_outside)

def limit (s : Cpu) := s.mem.readSize .q s.regs.rsp

theorem read_limit (m : Mem) (base value : Val) :
    (m.writeSize .q (base + 8) value).readSize .q base = m.readSize .q base := by
  apply read_word_unchanged
  intro i hi
  apply writeN_outside
  intro j hj
  change j < 8 at hj
  intro eq
  rw [BitVec.add_assoc,show (8 : Val) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add] at eq
  rw [BitVec.add_right_inj] at eq
  have nat := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at nat
  omega

theorem Range.slots {s t : Cpu} (r : Range s t) :
    limit t = stop s ∧ eventCount t = 0 ∧ t.regs.r15 = start s := by
  unfold limit eventCount
  have sp : t.regs.rsp = s.regs.rsp := by rw [r.args]; rfl
  rw [r.memory,sp,locals,read_limit,read_write_word,read_write_word,r.args]
  exact ⟨rfl,rfl,rfl⟩

def gateCode : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 3),5⟩,⟨.bin .cmp .q (.reg .r15) (.mem (fromReg .rsp 0)),4⟩,
   ⟨.jcc .ae 399,6⟩]

set_option maxHeartbeats 30000000 in
theorem gate_decoded (l : LinkLayout) :
    ∀ p ∈ [77,82,86].zip gateCode, decodeAt l p.1 = some p.2 := by
  have all : ([77,82,86].zip gateCode).all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
