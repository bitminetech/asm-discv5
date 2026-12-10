import Models.Discv5SessionPutX86_64

namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 5000

theorem decoded_image : offsets.map (fun off => decode (Image.x86_64.drop off)) = instructions.map some := by
  decide +kernel

theorem encoded_extents :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64.length] := by
  decide +kernel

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

theorem find_call_target (base : Address) :
    base + 29#64 + 5#64 + (-162#64) = findTarget base := by
  simp only [findTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem first_copy_call_target (base : Address) :
    base + 101#64 + 5#64 + (-7066#64) = copyTarget base := by
  simp only [copyTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem second_copy_call_target (base : Address) :
    base + 118#64 + 5#64 + (-7083#64) = copyTarget base := by
  simp only [copyTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Discv5.SessionPut.X86_64
