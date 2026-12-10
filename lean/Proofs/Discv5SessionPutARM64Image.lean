import Models.Discv5SessionPutARM64

namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 4096

theorem decoded_image : Image.arm64Words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_image {base : Address} {mem : Memory} (image : ImageLoaded base mem) (i : Site) :
    (program base).fetchMem mem (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode Image.arm64Words[j.val]! = some instructions[j.val]! := by
    decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem Replay.append {base stop : Address} {s t u : State} {head tail : List Access}
    (a : Replay base stop s head t) (b : Replay base stop t tail u) :
    Replay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next running inside opcode _ ih => exact .next running inside opcode (ih b)

/-- Every prefix of a fetched replay ends at an actual intermediate state. -/
theorem Replay.prefix {base stop : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) (n : Nat) :
    ∃ m, Replay base stop s (events.take n) m ∧
      Replay base stop m (events.drop n) t := by
  induction run generalizing n with
  | done s =>
      refine ⟨s, ?_, ?_⟩ <;> simpa using (Replay.done (base := base) (stop := stop) s)
  | @next s t i trace running inside opcode rest ih =>
      cases n with
      | zero => exact ⟨s, .done s, .next running inside opcode rest⟩
      | succ n =>
          obtain ⟨m, a, b⟩ := ih n
          exact ⟨m, .next running inside opcode a, b⟩

theorem Replay.native {base stop : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) : StepsUntil (program base) (fun st => st.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next running inside opcode _ ih => exact .step inside (.exec running opcode) ih

end Discv5.SessionPut.ARM64
