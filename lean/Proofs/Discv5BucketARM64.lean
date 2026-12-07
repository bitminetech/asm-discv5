import Models.Discv5BucketARM64

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

theorem call_target (base : Address) : base + 32 + (-7712#64) = target base := by
  rw [target, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem call_resume (base : Address) : base + 32 + 4 = resume base := by
  rw [resume, BitVec.add_assoc]
  rfl

theorem Replay.append {base stop : Address} {s m t : State} {head tail : List Access}
    (first : Replay base stop s head m) (rest : Replay base stop m tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next run inside fetch _ ih => exact .next run inside fetch (ih rest)

theorem image_fetch {base : Address} {m : Memory} (image : ImageLoaded base m) (i : Fin 18) :
    (program base).fetchMem m (base + BitVec.ofNat 64 (4 * i.val)) = some instructions[i.val]! := by
  have decoded : ∀ j : Fin 18, decode words[j.val]! = some instructions[j.val]! := by decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

private theorem observe_agrees (s : State) {i : Instr}
    (member : i ∈ Discv5.LogDistance.ARM64.instructions) :
    observe s i = logAccess (Discv5.LogDistance.ARM64.observe i s) := by
  simp only [Discv5.LogDistance.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> rfl

theorem inline_log_replay {base stop callee : Address} {s t : State}
    {trace : List Discv5.LogDistance.ARM64.Access}
    (replay : Discv5.LogDistance.ARM64.Retires callee s trace t)
    (away : ∀ event ∈ trace, event.1 ≠ stop) :
    Replay base stop s (trace.map logAccess) t := by
  induction replay with
  | done => exact .done _
  | next i running fetched member step _ _ ih =>
    have before := away _ (List.mem_cons_self)
    have tail := ih (fun event belongs => away event (List.mem_cons_of_mem _ belongs))
    rw [← step] at tail
    have path : Replay base stop _ (observe _ i :: _) _ := .next running before fetched tail
    simpa only [List.map_cons, observe_agrees _ member] using path

end Discv5.Bucket.ARM64
