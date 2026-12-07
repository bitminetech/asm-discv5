import Models.Discv5CandidateInsertARM64
import Proofs.Discv5BucketARM64Frame

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

theorem decoded_image : words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_image {base : Address} {memory : Memory} (image : ImageLoaded base memory) (site : Site) :
    (program base).fetchMem memory (sitePC base site) = some instructions[site.val]! := by
  have decoded : ∀ j : Site, decode words[j.val]! = some instructions[j.val]! := by
    decide +kernel
  obtain ⟨aligned, executable, word⟩ := image site
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded site

theorem linked_targets (base : Address) :
    sitePC base 14 + (-11736#64) = equalAddress base ∧
    sitePC base 18 + (-296#64) = findAddress base ∧
    sitePC base 29 + (-196#64) = closerAddress base ∧
    sitePC base 46 + (-11960#64) = copyAddress base ∧
    sitePC base 54 + (-11992#64) = copyAddress base := by
  simp only [sitePC, equalAddress, findAddress, closerAddress, copyAddress, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem caller_in_code (base : Address) : callerCode base ∈ code base := by simp [code]

theorem caller_valid {s : State} (entry : Entry s) : (callerCode s.pc).Valid :=
  entry.codeValid _ (caller_in_code s.pc)

theorem retire_at {s current next : State} (entry : Entry s) (i : Site)
    (loaded : ImageLoaded s.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC s.pc i)
    (effect : (program s.pc).evalInst instructions[i.val]! current = next) :
    Replay s.pc (returnPC s) current [observe s.pc current instructions[i.val]!] next := by
  have inside : (callerCode s.pc).Contains current.pc := by
    rw [pc]
    exact Discv5.Bucket.ARM64.offset_in (caller_valid entry) (by
      change 4 * i.val < 292
      have := i.isLt
      omega)
  have allowed : current.pc ≠ returnPC s := by
    intro same
    apply (entry.returnOutside 0 (by decide)).1 _ (caller_in_code s.pc)
    simpa [← same] using inside
  rw [← effect]
  exact .next running allowed (pc.symm ▸ fetch_image loaded i) (.done _)

theorem Replay.append {base stop : Address} {s t u : State} {first second : List Access}
    (left : Replay base stop s first t) (right : Replay base stop t second u) :
    Replay base stop s (first ++ second) u := by
  induction left with
  | done => exact right
  | next running inside fetched _ ih => exact .next running inside fetched (ih right)

theorem Replay.native {base stop : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) : StepsUntil (program base) (fun st => st.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next running inside fetched _ ih => exact .step inside (.exec running fetched) ih

theorem match_prefix {base stop : Address} {s t u : State} {canonical actual : List Access}
    (first : Replay base stop s canonical t) (returned : t.pc = stop)
    (second : Replay base stop s actual u) :
    actual.length ≤ canonical.length ∧ (u.pc = stop → actual = canonical ∧ u = t) := by
  induction first generalizing actual u with
  | done s =>
    cases second with
    | done => exact ⟨Nat.le_refl 0, fun _ => ⟨rfl, rfl⟩⟩
    | next _ inside => exact False.elim (inside returned)
  | @next s t instruction remaining running inside fetched rest ih =>
    cases second with
    | done => exact ⟨Nat.zero_le _, fun h => False.elim (inside h)⟩
    | next _ _ other tail =>
      cases Option.some.inj (fetched.symm.trans other)
      obtain ⟨length, complete⟩ := ih returned tail
      refine ⟨Nat.succ_le_succ length, fun h => ?_⟩
      obtain ⟨traceEq, stateEq⟩ := complete h
      exact ⟨congrArg (_ :: ·) traceEq, stateEq⟩

end Discv5.CandidateInsert.ARM64
