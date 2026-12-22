import ImportedProofs.Secp256k1Sign.StepChoiceARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def routeTests (kind : Word) (ts : List Choice) :=
  (checks kind ts).flatMap choiceCode

theorem route_effect (s : State) (base : Word) {first : Option Choice} {ts : List Choice}
    (ordered : Discv5.Step.Order first ts) (pc : s.pc = base + BitVec.ofNat 64 (choicePC first)) :
    let u := runDecoded (routeTests (s.readReg64 .x9) ts) s
    u.pc = base + BitVec.ofNat 64 (routePC (destination (s.readReg64 .x9) ts)) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  induction ordered generalizing s with
  | nil => exact ⟨pc,rfl,rfl,rfl,rfl⟩
  | @cons t ts _ ih =>
    obtain ⟨ip,regs,sp,status,mem⟩ := choice_effect s base t pc
    unfold routeTests
    rw [checks,destination]
    by_cases same : ¬t.bypass (s.readReg64 .x9) = true
    · rw [if_neg same,if_neg same,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [if_neg same] at ip
      exact ⟨ip,regs,sp,status,mem⟩
    rw [if_pos (not_not.mp same),if_pos (not_not.mp same),List.flatMap_cons,run_append]
    rw [if_pos (not_not.mp same)] at ip
    obtain ⟨last,r,h,v,m⟩ := ih _ ip
    have tag : (runDecoded (choiceCode t) s).readReg64 .x9 = s.readReg64 .x9 := by
      change (runDecoded (choiceCode t) s).regs.read _ = s.regs.read _
      rw [regs]
    rw [tag] at last r h v m
    exact ⟨last,r.trans regs,h.trans sp,v.trans status,m.trans mem⟩

end Discv5.Step.ARM64
