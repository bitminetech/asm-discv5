import Models.Discv5LocalRecordARM64

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

theorem decode_image : words.map decode = instructions.map some := by decide +kernel

theorem fetch_image {base : Address} {m : Memory} (loaded : ImageLoaded base m) (i : Site) :
    (program base).fetchMem m (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode words[j.val]! = some instructions[j.val]! := by decide +kernel
  obtain ⟨aligned, executable, word⟩ := loaded i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem copy_target (base : Address) : sitePC base 22 + (-2744#64) = copyPC base := by
  unfold sitePC copyPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Replay.append {base stop : Address} {s m t : State} {head tail : List Access}
    (first : Replay base stop s head m) (rest : Replay base stop m tail t) : Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next i live inside pc fetched _ ih => exact .next i live inside pc fetched (ih rest)

theorem Replay.retire {base stop : Address} {s t : State} (i : Site)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (inside : s.pc ≠ stop) (pc : s.pc = sitePC base i)
    (step : (program base).evalInst instructions[i.val]! s = t) : Replay base stop s [observe s instructions[i.val]!] t := by
  rw [← step]
  exact .next i live inside pc (by rw [pc]; exact fetch_image loaded i) (.done _)

end Discv5.LocalRecord.ARM64
