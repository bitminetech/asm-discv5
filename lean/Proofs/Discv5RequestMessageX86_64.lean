import Models.Discv5RequestMessageX86_64

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4096

theorem decoded_image : offsets.map (fun off => decode (Image.x86_64.drop off)) = instructions.map some := by
  decide +kernel

theorem encoded_extents :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64.length] := by
  decide +kernel

theorem store_call_target (base : Address) : sitePC base 14 + 5#64 + (-10273#64) = storeTarget base := by
  change base + 44#64 + 5#64 + (-10273#64) = base - 0x27f0#64
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem ping_call_target (base : Address) : sitePC base 21 + 5#64 + (-10075#64) = uintTarget base := by
  change base + 70#64 + 5#64 + (-10075#64) = base - 0x2710#64
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem distance_call_target (base : Address) : sitePC base 33 + 5#64 + (-10123#64) = uintTarget base := by
  change base + 118#64 + 5#64 + (-10123#64) = base - 0x2710#64
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem finish_call_target (base : Address) : sitePC base 44 + 5#64 + (-1426#64) = finishTarget base := by
  change base + 157#64 + 5#64 + (-1426#64) = base - 0x4f0#64
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem fetch_site (base : Address) (s : Cpu) (i : Site)
    (loaded : ImageLoaded base s.mem) (here : s.rip = sitePC base i) :
    fetch base s = some (instructionAt i) := by
  have fits : i.val < offsets.length := i.isLt
  have bounded : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
  rw [sitePC, getElem!_pos offsets i.val fits] at here
  have member : offsets[i.val] ∈ offsets := List.getElem_mem fits
  have offset : (s.rip - base).toNat = offsets[i.val] := by
    rw [here, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_trans (bounded _ member) (by decide))]
  have each := congrArg (fun l : List (Option Instr) => l[i.val]?) decoded_image
  have instrFits : i.val < instructions.length := i.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem fits, List.getElem?_eq_getElem instrFits, Option.map_some] at each
  unfold fetch
  rw [offset, if_pos (bounded _ member), if_pos member, loaded]
  simpa only [instructionAt, getElem!_pos instructions i.val instrFits] using Option.some.inj each

theorem Replay.append {base stop : Address} {s t u : Cpu} {a b : List Access}
    (first : Replay base stop s a t) (last : Replay base stop t b u) : Replay base stop s (a ++ b) u := by
  induction first with
  | done => exact last
  | next live inside opcode _ ih => exact .next live inside opcode (ih last)

theorem Replay.first_unique {base stop : Address} {s a b : Cpu} {x y : List Access}
    (left : Replay base stop s x a) (right : Replay base stop s y b)
    (ra : a.rip = stop) (rb : b.rip = stop) : a = b ∧ x = y := by
  induction left generalizing b y with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ outside _ _ => exact (outside ra).elim
  | next _ outside fetch _ ih =>
    cases right with
    | done => exact (outside rb).elim
    | next _ _ other rest =>
      cases Option.some.inj (fetch.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih rest ra rb
      exact ⟨rfl, rfl⟩

end Discv5.RequestMessage.X86_64
