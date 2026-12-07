import Models.Discv5RequestMatchARM64

namespace Discv5.RequestMatch.ARM64

open Arm64 Discv5.Baseline

theorem decoded_image : Image.arm64.map decode = instructions.map some := by
  decide +kernel

def callSite (ep : Bool) : Site := if ep then 35 else 29
def resumeSite (ep : Bool) : Site := if ep then 36 else 30
def callDelta (ep : Bool) : Address := if ep then -7660#64 else -7636#64

theorem branch_target (base : Address) (ep : Bool) : sitePC base (callSite ep) + callDelta ep = target base := by
  cases ep
  · change base + 116#64 + (-7636#64) = base - 7520#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  · change base + 140#64 + (-7660#64) = base - 7520#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl

theorem branch_resume (base : Address) (ep : Bool) : sitePC base (callSite ep) + 4#64 = resume base ep := by
  cases ep
  · change base + 116#64 + 4#64 = base + 120#64
    rw [BitVec.add_assoc]
    rfl
  · change base + 140#64 + 4#64 = base + 144#64
    rw [BitVec.add_assoc]
    rfl

theorem call_opcode (ep : Bool) : instructions[(callSite ep).val]! = .bl (callDelta ep) := by
  cases ep <;> rfl

theorem fetch_image {base : Address} {mem : Memory} (image : ImageLoaded base mem) (i : Site) :
    (program base).fetchMem mem (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode Image.arm64[j.val]! = some instructions[j.val]! := by
    decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem Replay.append {base stop : Address} {s t u : State} {head tail : List Access}
    (a : Replay base stop s head t) (b : Replay base stop t tail u) :
    Replay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next running inside opcode _ ih => exact .next running inside opcode (ih b)

theorem Replay.native {base stop : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) : StepsUntil (program base) (fun st => st.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next running inside opcode _ ih => exact .step inside (.exec running opcode) ih

end Discv5.RequestMatch.ARM64
