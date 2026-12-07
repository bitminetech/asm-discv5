import Models.Discv5LookupDistancesARM64
import Proofs.Discv5BucketARM64Frame

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline

theorem decode_image : words.map decode = instructions.map some := by decide +kernel

theorem call_target (base : Address) : base + 28 + (-11964#64) = calleeAddress base := by
  rw [calleeAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem same_fetch (base pc : Address) (mem : Memory) :
    (Discv5.Bucket.ARM64.program base).fetchMem mem pc = (program base).fetchMem mem pc := rfl

theorem image_fetch {base : Address} {mem : Memory} (loaded : ImageLoaded base mem) (i : Fin 40) :
    (program base).fetchMem mem (base + BitVec.ofNat 64 (4 * i.val)) = some instructions[i.val]! := by
  have decoded : ∀ index : Fin 40, decode words[index.val]! = some instructions[index.val]! := by
    decide +kernel
  obtain ⟨aligned, exec, word⟩ := loaded i
  simpa only [Program.fetchMem, aligned, if_pos, exec, word] using decoded i

theorem retire_at {initial s t : State} (entry : Entry initial) (i : Fin 40)
    (loaded : ImageLoaded initial.pc s.mem) (running : s.status = .Running)
    (pc : s.pc = initial.pc + BitVec.ofNat 64 (4 * i.val))
    (step : (program initial.pc).evalInst instructions[i.val]! s = t) :
    Replay initial.pc (continuation initial) s [observe s instructions[i.val]!] t := by
  have inside : s.pc ≠ continuation initial := by
    intro eq
    exact entry.continuationSeparate.1 (eq ▸ pc ▸ Discv5.Bucket.ARM64.offset_in entry.callerCodeValid
      (show 4 * i.val < (callerCode initial).size by change 4 * i.val < 160; have := i.isLt; omega))
  rw [← step]
  exact .next running inside (by rw [pc]; exact image_fetch loaded i) (.done _)

theorem first_return {base stop : Address} {s t : State} {trace : List Access}
    (run : Replay base stop s trace t) : StepsUntil (program base) (fun u => u.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next running inside fetched _ ih =>
    exact .step inside (.exec running (same_fetch _ _ _ ▸ fetched)) ih

private theorem no_hooks (base address : Address) : (program base).externAt? address = none := rfl

private theorem step_deterministic (base : Address) {s a b : State}
    (first : Step (program base) s a) (second : Step (program base) s b) : a = b := by
  cases first <;> cases second <;> simp_all [no_hooks]

theorem first_return_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b)
    (ar : a.pc = stop) (br : b.pc = stop) : a = b := by
  induction left generalizing b with
  | refl =>
    cases right with
    | refl => rfl
    | step outside _ _ => exact False.elim (outside ar)
  | step outside first _ ih =>
    cases right with
    | refl => exact False.elim (outside br)
    | step _ second rest =>
      cases step_deterministic base first second
      exact ih rest ar br

end Discv5.LookupDistances.ARM64
