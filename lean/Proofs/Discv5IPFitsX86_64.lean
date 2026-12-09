import Models.Discv5IPFitsX86_64

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline

theorem decoded_image :
    offsets.map (fun off => decode (Image.x86_64.drop off)) = instructions.map some := by
  decide +kernel

theorem encoded_extents :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64.length] := by
  decide +kernel

theorem fetch_caller_site {base : Val} {s : Cpu} (i : Site)
    (loaded : ImageLoaded base s.mem) (here : s.rip = sitePC base i) :
    fetchCaller base s = some (instructionAt i) := by
  have bound : i.val < offsets.length := i.isLt
  have valid : ∀ off ∈ offsets, off < 2^64 := by decide +kernel
  have member : offsets[i.val] ∈ offsets := List.getElem_mem bound
  have off : (s.rip - base).toNat = offsets[i.val] := by
    rw [here, sitePC, getElem!_pos offsets i.val bound, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (valid _ member)]
  have known := congrArg (fun image : List (Option Instr) => image[i.val]?) decoded_image
  have fits : i.val < instructions.length := i.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem bound, List.getElem?_eq_getElem fits,
    Option.map_some] at known
  unfold fetchCaller
  rw [off, if_pos member, loaded]
  simpa only [instructionAt, getElem!_pos instructions i.val fits] using Option.some.inj known

theorem fetch_caller {base : Val} {s : Cpu} (i : Site)
    (loaded : ImageLoaded base s.mem) (here : s.rip = sitePC base i) :
    fetch base s = some (instructionAt i) := by
  unfold fetch
  rw [fetch_caller_site i loaded here]
  rfl

private theorem offset_inside {base pc : Val} {size : Nat} (valid : (Region.mk base size).Valid)
    (found : (pc - base).toNat < size) : (Region.mk base size).Contains pc := by
  change base.toNat + size ≤ 2^64 at valid
  have noWrap : base.toNat + (pc - base).toNat < 2^64 := by omega
  have pcEq : base + (pc - base) = pc := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have atPC := congrArg BitVec.toNat pcEq
  rw [BitVec.toNat_add_of_lt noWrap] at atPC
  change base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + size
  omega

theorem fetch_caller_outside {base : Val} {s : Cpu} (valid : (Region.mk base Image.x86_64.length).Valid)
    (outside : ¬(Region.mk base Image.x86_64.length).Contains s.rip) : fetchCaller base s = none := by
  have bounds : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
  exact if_neg (fun mem => outside (offset_inside valid (bounds _ mem)))

theorem fetch_lan_outside {base : Val} {s : Cpu}
    (valid : (Region.mk base IPLAN.Image.x86_64.length).Valid)
    (outside : ¬(Region.mk base IPLAN.Image.x86_64.length).Contains s.rip) :
    IPLAN.X86_64.fetch base s = none := by
  have bounds : ∀ off ∈ IPLAN.X86_64.offsets, off < IPLAN.Image.x86_64.length := by decide +kernel
  exact if_neg (fun mem => outside (offset_inside valid (bounds _ mem)))

theorem fetch_lan {base : Val} {s : Cpu} {i : Instr}
    (valid : (Region.mk base Image.x86_64.length).Valid)
    (outside : ¬(Region.mk base Image.x86_64.length).Contains s.rip)
    (child : IPLAN.X86_64.fetch (lanTarget base) s = some i) : fetch base s = some i := by
  unfold fetch
  rw [fetch_caller_outside valid outside]
  change (IPLAN.X86_64.fetch (lanTarget base) s).orElse _ = _
  rw [child]
  rfl

theorem fetch_prefix {base : Val} {s : Cpu} {i : Instr}
    (valid : (Region.mk base Image.x86_64.length).Valid)
    (lanValid : (Region.mk (lanTarget base) IPLAN.Image.x86_64.length).Valid)
    (outside : ¬(Region.mk base Image.x86_64.length).Contains s.rip)
    (lanOutside : ¬(Region.mk (lanTarget base) IPLAN.Image.x86_64.length).Contains s.rip)
    (child : Discv5.Model.PrefixEqual.X86_64.fetch (prefixTarget base) s = some i) : fetch base s = some i := by
  unfold fetch
  rw [fetch_caller_outside valid outside]
  change (IPLAN.X86_64.fetch (lanTarget base) s).orElse _ = _
  rw [fetch_lan_outside lanValid lanOutside]
  exact child

theorem call_binding (base : Val) :
    sitePC base 19 + 5#64 + (-345#64) = lanTarget base ∧
    sitePC base 42 + 5#64 + (-263#64) = prefixTarget base ∧
    sitePC base 49 + 5#64 + (-484#64) = lanTarget base := by
  simp only [sitePC, lanTarget, prefixTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

theorem Replay.append {base stop : Val} {s t u : Cpu} {head tail : List Access}
    (first : Replay base stop s head t) (second : Replay base stop t tail u) :
    Replay base stop s (head ++ tail) u := by
  induction first with
  | done => exact second
  | next live inside fetched _ ih => exact .next live inside fetched (ih second)

theorem Replay.unique {base stop : Val} {s t u : Cpu} {left right : List Access}
    (first : Replay base stop s left t) (returned : t.rip = stop)
    (second : Replay base stop s right u) (otherReturned : u.rip = stop) : t = u ∧ left = right := by
  induction first generalizing u right with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ inside => exact False.elim (inside returned)
  | next _ inside fetched _ ih =>
    cases second with
    | done => exact False.elim (inside otherReturned)
    | next _ _ otherFetched tail =>
      cases Option.some.inj (fetched.symm.trans otherFetched)
      obtain ⟨same, trace⟩ := ih returned tail otherReturned
      exact ⟨same, congrArg (_ :: ·) trace⟩

end Discv5.IPFits.X86_64
