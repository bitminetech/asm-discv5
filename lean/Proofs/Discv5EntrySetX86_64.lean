import Models.Discv5EntrySetX86_64
import X86.Theorems

namespace Discv5.EntrySet.X86_64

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

theorem call_sites : instructionAt (50 : Site) = ⟨.call (.rel (-5412#64)),5⟩ ∧
    instructionAt (64 : Site) = ⟨.call (.rel (-5473#64)),5⟩ ∧
    instructionAt (69 : Site) = ⟨.call (.rel (-5493#64)),5⟩ := by decide +kernel

theorem shift_target (base : Address) :
    sitePC base 50 + 5#64 + (-5412#64) = copyTarget base := by
  simp only [sitePC, copyTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem key_target (base : Address) :
    sitePC base 64 + 5#64 + (-5473#64) = copyTarget base := by
  simp only [sitePC, copyTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem value_target (base : Address) :
    sitePC base 69 + 5#64 + (-5493#64) = copyTarget base := by
  simp only [sitePC, copyTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Discv5.EntrySet.X86_64
