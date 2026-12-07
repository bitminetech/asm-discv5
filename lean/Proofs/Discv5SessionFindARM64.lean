import Models.Discv5SessionFindARM64

namespace Discv5.SessionFind.ARM64

open Arm64 Discv5.Baseline

theorem decoded_image : Image.arm64.map decode = instructions.map some := by
  decide +kernel

theorem branch_target (base : Address) (ep : Bool) : sitePC base (compareSite ep) + displacement ep = target base := by
  cases ep
  · change base + 88#64 + (-6776#64) = base - 6688#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  · change base + 108#64 + (-6796#64) = base - 6688#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl

theorem branch_resume (base : Address) (ep : Bool) : sitePC base (compareSite ep) + 4#64 = resume base ep := by
  cases ep
  · change base + 88#64 + 4#64 = base + 92#64
    rw [BitVec.add_assoc]
    rfl
  · change base + 108#64 + 4#64 = base + 112#64
    rw [BitVec.add_assoc]
    rfl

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

end Discv5.SessionFind.ARM64
