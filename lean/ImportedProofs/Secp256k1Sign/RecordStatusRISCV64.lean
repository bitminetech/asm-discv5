import ImportedProofs.Secp256k1Sign.RecordCryptoArgsRISCV64
import ImportedProofs.Secp256k1Sign.StatusRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.IDSign.RISCV64 (loadFour skipInvalid invalid translate status_effect)
open Discv5.Imported.Secp256k1Sign.Supplier (remap)
open Discv5.Reseed.RISCV64 (fetchGranules)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

def stopOnError : Instruction := ⟨.branch .ne 10 0 72,2⟩
def statusOps (rc : Addr) : List (Nat × StepOp) :=
  [(0xaa,ordinary loadFour),(0xac,ordinary skipInvalid)] ++
  (if rc = 4#64 then [(0xb0,ordinary invalid)] else []) ++ [(0xb2,ordinary stopOnError)]

def statusSites (l : LinkLayout) (rc : Addr) :=
  slice l 55 2 ++ (if rc = 4#64 then slice l 57 1 else []) ++ slice l 58 1

theorem status_decode (l : LinkLayout) (rc : Addr) :
    (statusSites l rc).map projectAt = (statusOps rc).map expectedAt := by
  unfold statusSites statusOps
  split <;> cases l <;> rfl

variable {s : CPU} {l : LinkLayout}

theorem normalized (s : CPU) :
    execute (statusOps (s.reg 10)) s = stopOnError.step (translate s) := by
  unfold statusOps translate
  split <;> rfl

theorem status_path (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0xaa) :
    LogicalLocalPath l (linkedAddress l) s (statusSites l (s.reg 10))
      (stopOnError.step (translate s)) := by
  rw [← normalized]
  apply follow_path code _ (status_decode l _)
  · have endPC : (translate s).pc = linkedAddress l + 0xb2 := by
      rw [(status_effect s).2.1,pc,BitVec.add_assoc];rfl
    have skip : (loadFour.step s).pc = linkedAddress l + 0xac := by
      change s.pc + 2 = _
      rw [pc,BitVec.add_assoc];rfl
    unfold statusOps
    by_cases adjust : s.reg 10 = 4#64
    · rw [if_pos adjust]
      unfold translate at endPC
      rw [if_pos adjust] at endPC
      refine ⟨pc,.inl rfl,skip,.inl rfl,?_,.inl rfl,endPC,.inl rfl,trivial⟩
      change (skipInvalid.step (loadFour.step s)).pc = linkedAddress l + 0xb0
      change (skipInvalid.step (loadFour.step s)).pc + 2 = _ at endPC
      bv_omega
    · rw [if_neg adjust]
      unfold translate at endPC
      rw [if_neg adjust] at endPC
      exact ⟨pc,.inl rfl,skip,.inl rfl,endPC,.inl rfl,trivial⟩
  intro op mem
  unfold statusSites at mem
  split at mem <;> simp only [List.mem_append,List.not_mem_nil,or_false] at mem <;>
    repeat first | exact List.mem_of_mem_drop (List.mem_of_mem_take mem) | rcases mem with mem | mem

theorem status_branch (pc : s.pc = linkedAddress l + 0xaa) :
    let t := stopOnError.step (translate s)
    let rc := remap (s.reg 10)
    t.pc = linkedAddress l + (if rc = 0 then 0xb4 else 0xfa) ∧ t.mem = s.mem ∧
      t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18 ∧ t.reg 10 = rc := by
  obtain ⟨result,ip,mem,sp⟩ := status_effect s
  have saved : (translate s).reg 9 = s.reg 9 ∧ (translate s).reg 18 = s.reg 18 := by
    unfold translate
    split <;> simp (config := {decide := true}) [invalid,skipInvalid,loadFour,Instruction.step,
      CPU.reg,CPU.put,CPU.advance,Branch.taken] <;> split <;> simp
  have run : stopOnError.step (translate s) =
      if (translate s).reg 10 = 0 then (translate s).advance 2 else (translate s).advance 72 := by
    simp [stopOnError,Instruction.step,Branch.taken]
    rfl
  dsimp only
  rw [run,result]
  split <;> refine ⟨?_,mem,sp,saved.1,saved.2,result⟩ <;> simp [CPU.advance,ip,pc,BitVec.add_assoc]

theorem status_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (statusSites l (s.reg 10)) =
      fetchGranules s.pc 2 ++
        (fetchGranules (s.pc + 2) 4 ++
          ((if s.reg 10 = 4#64 then fetchGranules (s.pc + 6) 2 else []) ++
            fetchGranules (s.pc + 8) 2)) := by
  have test : skipInvalid.step (loadFour.step s) =
      if s.reg 10 = 4#64 then (loadFour.step s).advance 4 else (loadFour.step s).advance 6 := by
    have five : (loadFour.step s).reg 5 = 4#64 := by simp [loadFour,Instruction.step,CPU.reg,CPU.advance,CPU.put]
    have ten : (loadFour.step s).reg 10 = s.reg 10 := by simp [loadFour,Instruction.step,CPU.reg,CPU.advance,CPU.put]
    generalize eq : loadFour.step s = u at five ten ⊢
    simp [skipInvalid,Instruction.step,Branch.taken]
    change u.reg 10#5 = s.reg 10#5 at ten
    change u.reg 5#5 = 4#64 at five
    rw [ten,five]
    rfl
  let t := skipInvalid.step (loadFour.step s)
  unfold statusSites
  by_cases adjust : s.reg 10 = 4#64
  · rw [if_pos adjust]
    have ip : t.pc = s.pc + 6 := by
      rw [show t = _ from test,if_pos adjust]
      change s.pc + 2 + 4 = _
      rw [BitVec.add_assoc];rfl
    have next : (invalid.step t).pc = s.pc + 8 := by
      change t.pc + 2 = _
      rw [ip,BitVec.add_assoc];rfl
    have raw : wrapperObservations s (slice l 55 2 ++ slice l 57 1 ++ slice l 58 1) =
        (fetchGranules s.pc 2 ++ []) ++ ((fetchGranules (s.pc+2) 4 ++ []) ++
        ((fetchGranules t.pc 2 ++ []) ++ ((fetchGranules (invalid.step t).pc 2 ++ []) ++ []))) := by
      cases l <;> rfl
    simp only [raw,if_pos adjust,ip,next,List.append_nil]
  · rw [if_neg adjust]
    have ip : t.pc = s.pc + 8 := by
      rw [show t = _ from test,if_neg adjust]
      change s.pc + 2 + 6 = _
      rw [BitVec.add_assoc];rfl
    have raw : wrapperObservations s (slice l 55 2 ++ [] ++ slice l 58 1) =
        (fetchGranules s.pc 2 ++ []) ++ ((fetchGranules (s.pc+2) 4 ++ []) ++
        ((fetchGranules t.pc 2 ++ []) ++ [])) := by
      cases l <;> rfl
    rw [raw,if_neg adjust,ip]
    simp only [List.append_nil,List.nil_append]

end Discv5.RecordBuild.RISCV64
