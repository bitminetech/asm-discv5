import Models.Discv5NodeAddX86_64

namespace Discv5.NodeAdd.X86_64

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The instruction encodings cover the complete, exact linked native image. -/
theorem encodings_image : encodings.flatMap Prod.fst = Image.x86_64 := by
  decide +kernel

/-- Every instruction boundary decodes to its checked instruction. -/
theorem decode_at_site : ∀ i : Site,
    decode (Image.x86_64.drop offsets[i.val]!) = some (instructionAt i) := by
  decide +kernel

theorem encoded_extents :
    (instructions.map X86.Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64.length] := by
  decide +kernel

theorem fetch_site (base : X86.Val) (s : X86.Cpu) (i : Site)
    (loaded : ImageLoaded base s.mem) (here : s.rip = sitePC base i) :
    fetch base s = some (instructionAt i) := by
  have fits : i.val < offsets.length := i.isLt
  have bounded : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
  rw [sitePC, getElem!_pos offsets i.val fits] at here
  have member : offsets[i.val] ∈ offsets := List.getElem_mem fits
  have offset : (s.rip - base).toNat = offsets[i.val] := by
    rw [here, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_trans (bounded _ member) (by decide))]
  have each := decode_at_site i
  unfold fetch
  rw [offset, if_pos member, loaded]
  simpa only [getElem!_pos offsets i.val fits] using each

end Discv5.NodeAdd.X86_64
