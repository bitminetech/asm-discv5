import Models.Discv5SetEndpointX86_64
import X86.Theorems

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

theorem decoded_image : offsets.map (fun off => decode (Image.x86_64.drop off)) =
    instructions.map some := by decide +kernel

theorem exact_extent : (instructions.map Instr.len).scanl Nat.add 0 =
    offsets ++ [Image.x86_64.length] := by decide +kernel

theorem fetch_at {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (i : Site) (ip : s.rip = sitePC base i) : fetch base s = some (instructionAt i) := by
  have within : offsets[i.val]! < 2^64 :=
    (show ∀ j : Site, offsets[j.val]! < 2^64 from by decide +kernel) i
  have diff : s.rip - base = BitVec.ofNat 64 offsets[i.val]! := by
    rw [ip, sitePC, BitVec.add_comm, BitVec.add_sub_cancel]
  unfold fetch
  rw [loaded, diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  have offIn : offsets[i.val]! ∈ offsets := by
    rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
    exact List.getElem_mem _
  rw [if_pos offIn]
  have matchAt := congrArg (fun xs : List (Option Instr) => xs[i.val]!) decoded_image
  simpa [instructionAt, getElem!_pos, show i.val < offsets.length from i.isLt,
    show i.val < instructions.length from i.isLt] using matchAt

theorem call_sites : instructionAt (18 : Site) = ⟨.call (.rel (-703#64)),5⟩ ∧
    instructionAt (30 : Site) = ⟨.call (.rel (-757#64)),5⟩ ∧
    instructionAt (43 : Site) = ⟨.call (.rel (-5871#64)),5⟩ ∧
    instructionAt (49 : Site) = ⟨.call (.rel (-835#64)),5⟩ := by decide +kernel

theorem entry_targets (base : Address) :
    sitePC base 18 + 5#64 + (-703#64) = entrySetTarget base ∧
    sitePC base 30 + 5#64 + (-757#64) = entrySetTarget base ∧
    sitePC base 49 + 5#64 + (-835#64) = entrySetTarget base := by
  simp only [sitePC, entrySetTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

theorem store_target (base : Address) :
    sitePC base 43 + 5#64 + (-5871#64) = storeBETarget base := by
  simp only [sitePC, storeBETarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem literal_targets (base : Address) :
    sitePC base 14 + 7#64 + (-3767#64) = base - 3724#64 ∧
    sitePC base 20 + 7#64 + (-3793#64) = base - 3720#64 ∧
    sitePC base 26 + 7#64 + (-3813#64) = base - 3716#64 ∧
    sitePC base 32 + 7#64 + (-3839#64) = base - 3712#64 := by
  simp only [sitePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Discv5.SetEndpoint.X86_64
