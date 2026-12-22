import ImportedProofs.Secp256k1Sign.StepTagCodeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


def selector (kind : Word) (ts : List Tag) :=
  (testedTags kind ts).flatMap (fun t => (tagCode t).map ordinary)

theorem select_effect (s : CPU) (base : Word) {first : Option Tag} {ts : List Tag}
    (ordered : Ordered first ts) (pc : s.pc = base + BitVec.ofNat 64 (tagOffset first)) :
    let u := execute (selector (s.reg 7) ts) s
    u.pc = base + BitVec.ofNat 64 (bodyOffset (picked (s.reg 7) ts)) ∧
    u.reg 6 = s.reg 6 ∧ u.reg 7 = s.reg 7 ∧ u.reg 10 = s.reg 10 ∧ Kept s u := by
  induction ordered generalizing s with
  | nil => exact ⟨pc,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => rfl⟩⟩
  | @cons t ts _ ih =>
    obtain ⟨ip,size,tag,err,k⟩ := test_effect s base t pc
    unfold selector
    rw [testedTags,picked]
    by_cases same : s.reg 7 = t.value
    · rw [if_pos same,if_pos same,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [if_pos same] at ip
      exact ⟨ip,size,tag,err,k⟩
    rw [if_neg same,if_neg same,List.flatMap_cons,run_append]
    rw [if_neg same] at ip
    obtain ⟨last,z,j,r,l⟩ := ih _ ip
    rw [tag] at last z j r l
    exact ⟨last,z.trans size,j,r.trans err,k.trans l⟩

end Discv5.Step.RISCV64
