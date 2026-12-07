import Models.Discv5SendPacketARM64

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)

theorem decode_image : arm64Words.map decode = instructions.map some := by decide +kernel

theorem fetch_image {base : Address} {m : Memory} (image : ImageLoaded base m) (i : Site) :
    (program base).fetchMem m (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode arm64Words[j.val]! = some instructions[j.val]! := by decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem action_target (base : Address) : sitePC base 15 + (-204#64) = actionPC base := by
  unfold sitePC actionPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem endpoint_target (base : Address) : sitePC base 21 + (-6596#64) = copyPC base := by
  unfold sitePC copyPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem copy_target (base : Address) : sitePC base 26 + (-6616#64) = copyPC base := by
  unfold sitePC copyPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Replay.append {base stop : Address} {s m t : State} {head tail : List Discv5.Bucket.ARM64.Access}
    (first : Replay base stop s head m) (rest : Replay base stop m tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next index running inside pc fetched _ ih => exact .next index running inside pc fetched (ih rest)

theorem retire_at {base stop : Address} {s t : State} (i : Site)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (internal : s.pc ≠ stop)
    (pc : s.pc = sitePC base i)
    (effect : (program base).evalInst instructions[i.val]! s = t) :
    Replay base stop s [observe s instructions[i.val]!] t := by
  rw [← effect]
  exact .next i live internal pc (by rw [pc]; exact fetch_image loaded i) (.done _)

end Discv5.SendPacket.ARM64
