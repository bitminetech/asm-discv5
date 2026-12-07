import Models.Discv5RequestMatchX86_64
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.RequestMatch.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4096


theorem decoded_image : offsets.map (fun off => decode (Image.x86_64.drop off)) = instructions.map some := by
  decide +kernel

theorem encoded_extents :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64.length] := by
  decide +kernel

def callSite (ep : Bool) : Site := if ep then 30 else 24
def resumeSite (ep : Bool) : Site := if ep then 31 else 25
def callDelta (ep : Bool) : Address := if ep then -7593#64 else -7570#64

theorem call_opcode (ep : Bool) : instructionAt (callSite ep) = ⟨.call (.rel (callDelta ep)), 5⟩ := by
  cases ep <;> rfl

theorem exact_target (base : Address) (ep : Bool) :
    sitePC base (callSite ep) + 5#64 + callDelta ep = target base := by
  cases ep
  · change base + 77#64 + 5#64 + (-7570#64) = base - 7488#64
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  · change base + 100#64 + 5#64 + (-7593#64) = base - 7488#64
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl

theorem exact_resume (base : Address) (ep : Bool) : sitePC base (callSite ep) + 5#64 = resume base ep := by
  cases ep
  · change base + 77#64 + 5#64 = base + 82#64
    rw [BitVec.add_assoc]
    rfl
  · change base + 100#64 + 5#64 = base + 105#64
    rw [BitVec.add_assoc]
    rfl

theorem resume_site (base : Address) (ep : Bool) : resume base ep = sitePC base (resumeSite ep) := by
  cases ep <;> rfl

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
  | next run inside op _ ih => exact .next run inside op (ih last)

theorem site_inside {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site) :
    (callerCode s).Contains (sitePC s.rip i) := by
  have within : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
  unfold sitePC
  rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
  exact Discv5.Bucket.X86_64.offset_in entry.callerCodeValid (within _ (List.getElem_mem i.isLt))

theorem retireAt {a : Authority} {s u v : Cpu} (entry : Entry a s) (i : Site)
    (loaded : ImageLoaded s.rip u.mem) (live : u.ms = none) (pc : u.rip = sitePC s.rip i)
    (effect : step (instructionAt i) u = v) :
    Replay s.rip (continuation s) u [observe u (instructionAt i)] v := by
  refine .next live ?_ (fetch_site s.rip u i loaded pc) ?_
  · intro eq
    exact entry.returnSeparate.1 ((pc.symm.trans eq) ▸ site_inside entry i)
  · rw [effect]
    exact .done _

end Discv5.RequestMatch.X86_64
