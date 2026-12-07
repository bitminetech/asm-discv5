import Models.Discv5RequestMessageARM64

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline

theorem decoded_image : Image.arm64.map decode = instructions.map some := by
  decide +kernel

theorem fetch_image {base : Address} {mem : Memory} (image : ImageLoaded base mem) (i : Site) :
    (program base).fetchMem mem (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode Image.arm64[j.val]! = some instructions[j.val]! := by
    decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem store_call_target (base : Address) : sitePC base 16 + (-10576#64) = storeTarget base := by
  change base + 64#64 + (-10576#64) = base - 0x2910#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem ping_call_target (base : Address) : sitePC base 24 + (-10368#64) = uintTarget base := by
  change base + 96#64 + (-10368#64) = base - 0x2820#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem distance_call_target (base : Address) : sitePC base 37 + (-10420#64) = uintTarget base := by
  change base + 148#64 + (-10420#64) = base - 0x2820#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem finish_call_target (base : Address) : sitePC base 48 + (-1600#64) = finishTarget base := by
  change base + 192#64 + (-1600#64) = base - 0x580#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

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

end Discv5.RequestMessage.ARM64
