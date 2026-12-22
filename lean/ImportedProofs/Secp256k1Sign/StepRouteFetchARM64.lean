import ImportedProofs.Secp256k1Sign.StepSelectPathARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

theorem issue_fragment (l : LinkLayout) {base : Word} {s : State} (pc : s.pc = base+568) :
    Fragment l base s issue := .atIndex l 142 _ rfl (by decide +kernel) pc

theorem route_fragment (l : LinkLayout) (s : State) (base : Word) {first : Option Choice} {ts : List Choice}
    (order : Discv5.Step.Order first ts) (pc : s.pc = base + BitVec.ofNat 64 (choicePC first)) :
    Fragment l base s (routeTests (s.readReg64 .x9) ts) := by
  induction order generalizing s with
  | nil => exact .empty
  | @cons t ts _ ih =>
    have test : Fragment l base s (choiceCode t) :=
      .atIndex l (choicePC (some t) / 4) _ (by cases t <;> rfl)
        (by cases t <;> decide +kernel) (by cases t <;> exact pc)
    unfold routeTests
    rw [checks]
    split
    next diff =>
      obtain ⟨ip,regs,_⟩ := choice_effect s base t pc
      rw [if_pos diff] at ip
      have rest := ih _ ip
      have tag : (runDecoded (choiceCode t) s).readReg64 .x9 = s.readReg64 .x9 := by
        change (runDecoded (choiceCode t) s).regs.read _ = s.regs.read _
        rw [regs]
      rw [tag] at rest
      exact test.append rest
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using test

end Discv5.Step.ARM64
