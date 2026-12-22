import ImportedProofs.Secp256k1Sign.StepChoiceRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def routeTests (kind : Word) (ts : List Choice) :=
  (checks kind ts).flatMap (fun t => (choiceCode t).map ordinary)

theorem route_effect (s : CPU) (base : Word) {first : Option Choice} {ts : List Choice}
    (ordered : Discv5.Step.Order first ts) (pc : s.pc = base + BitVec.ofNat 64 (choicePC first)) :
    let u := execute (routeTests (s.reg 5) ts) s
    u.pc = base + BitVec.ofNat 64 (routePC (destination (s.reg 5) ts)) ∧
    u.reg 5 = s.reg 5 ∧ u.reg 10 = s.reg 10 ∧ u.reg 11 = s.reg 11 ∧ Kept s u := by
  induction ordered generalizing s with
  | nil => exact ⟨pc,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => rfl⟩⟩
  | @cons t ts _ ih =>
    obtain ⟨ip,tag,arg,item,k⟩ := choice_effect s base t pc
    unfold routeTests
    rw [checks,destination]
    by_cases same : ¬t.bypass (s.reg 5) = true
    · rw [if_neg same,if_neg same,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [if_neg same] at ip
      exact ⟨ip,tag,arg,item,k⟩
    rw [if_pos (not_not.mp same),if_pos (not_not.mp same),List.flatMap_cons,run_append]
    rw [if_pos (not_not.mp same)] at ip
    obtain ⟨last,z,j,r,l⟩ := ih _ ip
    rw [tag] at last z j r l
    exact ⟨last,z,j.trans arg,r.trans item,k.trans l⟩

end Discv5.Step.RISCV64
