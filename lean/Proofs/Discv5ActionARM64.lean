import Models.Discv5ActionARM64
import Proofs.Discv5BucketARM64Frame

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

theorem decode_image : words.map decode = instructions.map some := by decide +kernel

theorem image_fetch {base : Address} {m : Memory} (image : ImageLoaded base m) (i : Fin 35) :
    (program base).fetchMem m (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Fin 35, decode words[j.val]! = some instructions[j.val]! := by decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem call_target (base : Address) : sitePC base 24 + (-6416#64) = childBase base := by
  unfold sitePC childBase
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem call_resume (base : Address) : sitePC base 24 + 4#64 = resumePC base := by
  unfold sitePC resumePC
  rw [BitVec.add_assoc]
  rfl

theorem branch_target (base : Address) : sitePC base 17 + 44#64 = retirePC base := by
  unfold sitePC retirePC
  rw [BitVec.add_assoc]
  rfl

theorem Replay.append {base stop : Address} {s m t : State} {head tail : List Access}
    (first : Replay base stop s head m) (rest : Replay base stop m tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next index running inside pc fetched _ ih => exact .next index running inside pc fetched (ih rest)

theorem call_site {actual : Nat} {initial current next : State} (entry : Entry actual initial) (i : Fin 35)
    (loaded : ImageLoaded initial.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC initial.pc i)
    (executed : (program initial.pc).evalInst instructions[i.val]! current = next) :
    Replay initial.pc (continuation initial) current [observe current instructions[i.val]!] next := by
  have internal : current.pc ≠ continuation initial := by
    intro eq
    have inside : (callerCode initial).Contains (sitePC initial.pc i) :=
      offset_in entry.callerValid (show 4 * i.val < (callerCode initial).size by
        change 4 * i.val < 140
        have := i.isLt
        omega)
    exact entry.continuationOutside.1 (eq ▸ pc ▸ inside)
  rw [← executed]
  exact .next i running internal pc (by rw [pc]; exact image_fetch loaded i) (.done _)

theorem stack_base_nat {actual : Nat} {s : State} (entry : Entry actual s) :
    (frame s).base.toNat = s.sp.toNat - 96 := BitVec.toNat_sub_of_le entry.stackLower

theorem stack_ok {actual : Nat} {s : State} (entry : Entry actual s) : (frame s).Valid := by
  change (frame s).base.toNat + 96 ≤ 2 ^ 64
  rw [stack_base_nat entry]
  have := s.sp.isLt
  omega

theorem stack_aligned {actual : Nat} {s : State} (entry : Entry actual s) : (frame s).base.toNat % 16 = 0 := by
  rw [stack_base_nat entry]
  have := entry.stackAligned
  have := entry.stackLower
  omega

theorem group_span {r : Region} {offset width : Nat} (valid : r.Valid) (fit : offset + width ≤ r.size) :
    ContainsSpan r (r.base + BitVec.ofNat 64 offset) width := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

end Discv5.Action.ARM64
