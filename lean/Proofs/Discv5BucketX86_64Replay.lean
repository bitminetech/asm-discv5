import Proofs.Discv5BucketX86_64Memory

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

theorem decoded_image : offsets.map (fun k => decode (image.drop k)) = instructions.map some := by
  decide +kernel

theorem call_target (base : Address) : (base + 18#64) + 5#64 + callDisplacement = target base := by
  rw [target, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem call_resume (base : Address) : (base + 18#64) + 5#64 = resume base := by
  rw [resume, BitVec.add_assoc]
  rfl

theorem Replay.append {base stop : Address} {s m t : Cpu} {head tail : List Access}
    (first : Replay base stop s head m) (rest : Replay base stop m tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next live inside fetch _ ih => exact .next live inside fetch (ih rest)

theorem Replay.unique {base stop : Address} {s a b : Cpu} {xs ys : List Access}
    (one : Replay base stop s xs a) (two : Replay base stop s ys b)
    (ar : a.rip = stop) (br : b.rip = stop) : a = b ∧ xs = ys := by
  induction one generalizing b ys with
  | done =>
    cases two with
    | done => exact ⟨rfl, rfl⟩
    | next _ inside _ _ => exact False.elim (inside ar)
  | next _ inside fetched _ ih =>
    cases two with
    | done => exact False.elim (inside br)
    | next _ _ other rest =>
      cases Option.some.inj (fetched.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih rest ar br
      exact ⟨rfl, rfl⟩

def pcAt (base : Address) (i : Fin 20) : Address := base + BitVec.ofNat 64 offsets[i.val]!

private theorem caller_offset (i : Fin 20) :
    offsets[i.val]! ∈ offsets ∧ offsets[i.val]! < image.length ∧
      decode (image.drop offsets[i.val]!) = some instructions[i.val]! := by
  exact (by decide +kernel : ∀ j : Fin 20, offsets[j.val]! ∈ offsets ∧ offsets[j.val]! < image.length ∧
    decode (image.drop offsets[j.val]!) = some instructions[j.val]!) i

private theorem caller_fetch {base : Address} {s : Cpu} (i : Fin 20)
    (loaded : ImageLoaded base s.mem) (here : s.rip = pcAt base i) :
    fetch base s = some instructions[i.val]! := by
  obtain ⟨member, fit, decoded⟩ := caller_offset i
  have offset : (s.rip - base).toNat = offsets[i.val]! := by
    rw [here, pcAt, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by change offsets[i.val]! < 50 at fit; omega)
  change memoryImage base s.mem = image at loaded
  simp only [fetch, offset, if_pos fit, if_pos member, loaded, decoded]

theorem retireAt {a : Authority} {s u v : Cpu} (entry : Entry a s) (i : Fin 20)
    (loaded : ImageLoaded s.rip u.mem) (live : u.ms = none) (here : u.rip = pcAt s.rip i)
    (exec : step instructions[i.val]! u = v) :
    Replay s.rip (continuation s) u [observe u instructions[i.val]!] v := by
  have outside : u.rip ≠ continuation s := by
    intro eq
    apply entry.returnSeparate.1
    rw [← eq, here, pcAt]
    exact offset_in entry.callerCodeValid (caller_offset i).2.1
  rw [← exec]
  exact .next live outside (caller_fetch i loaded here) (.done _)

private theorem callee_fetch {a : Authority} {s u : Cpu} (entry : Entry a s)
    (other : (calleeCode s).Contains u.rip) :
    fetch s.rip u = Discv5.LogDistance.X86_64.fetch (target s.rip) u := by
  have above : ¬(u.rip - s.rip).toNat < image.length := by
    intro inside
    apply entry.separateCode u.rip other
    have measured := offset_in entry.callerCodeValid inside
    change (callerCode s).Contains (s.rip + BitVec.ofNat 64 (u.rip - s.rip).toNat) at measured
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at measured
    exact measured
  simp only [fetch, if_neg above]

def logAccess (e : Discv5.LogDistance.X86_64.Access) : Access := ⟨e.1, e.2, none⟩

private theorem log_observe {s : Cpu} {i : Instr} (member : i ∈ Discv5.LogDistance.X86_64.instructions) :
    observe s i = logAccess (Discv5.LogDistance.X86_64.observe i s) := by
  simp only [Discv5.LogDistance.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem inline_log_replay {a : Authority} {s u v : Cpu} {events : List Discv5.LogDistance.X86_64.Access}
    (entry : Entry a s) (run : Discv5.LogDistance.X86_64.Retires (target s.rip) u events v)
    (inside : ∀ event ∈ events, (calleeCode s).Contains event.1) :
    Replay s.rip (continuation s) u (events.map logAccess) v := by
  induction run with
  | done => exact .done _
  | next i live fetched member exec frame tail ih =>
    have callee : (calleeCode s).Contains _ := inside _ List.mem_cons_self
    have away : _ ≠ continuation s := fun e => entry.returnSeparate.2.1 (e ▸ callee)
    have next := ih (fun event seen => inside event (List.mem_cons_of_mem _ seen))
    rw [← exec] at next
    have full : Replay s.rip (continuation s) _ (observe _ i :: _) _ :=
      .next live away ((callee_fetch entry callee).trans fetched) next
    simpa only [List.map_cons, log_observe member] using full

end Discv5.Bucket.X86_64
