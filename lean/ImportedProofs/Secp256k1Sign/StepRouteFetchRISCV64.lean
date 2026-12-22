import ImportedProofs.Secp256k1Sign.StepSelectPathRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

theorem issue_fragment (l : LinkLayout) {base : Word} {s : CPU} (pc : s.pc = base+448) :
    Fragment l base s (issue.map ordinary) :=
  .atIndex l 141 448 _ rfl (by repeat' first | exact trivial | refine ⟨fun _ => rfl,?_⟩) pc

def choiceIndex : Choice → Nat
  | .packet => 147
  | .peer => 151
  | .query => 155
  | .change => 160

theorem route_fragment (l : LinkLayout) (s : CPU) (base : Word)
    {first : Option Choice} {ts : List Choice}
    (order : Discv5.Step.Order first ts) (pc : s.pc = base + BitVec.ofNat 64 (choicePC first)) :
    Fragment l base s (routeTests (s.reg 5) ts) := by
  induction order generalizing s with
  | nil => exact .empty
  | @cons t ts _ ih =>
    have f := Fragment.atIndex (base := base) l (choiceIndex t) (choicePC (some t))
      ((choiceCode t).map ordinary) (by cases t <;> rfl) (by cases t <;> exact ⟨fun _ => rfl,trivial⟩) pc
    obtain ⟨ip,tag,_⟩ := choice_effect s base t pc
    unfold routeTests
    rw [checks]
    split
    next miss =>
      rw [if_pos miss] at ip
      have h := ih _ ip
      unfold routeTests at h
      rw [tag] at h
      rw [List.flatMap_cons]
      exact f.append h
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using f

end Discv5.Step.RISCV64
