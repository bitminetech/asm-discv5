import Models.Discv5ENREndpointX86_64

namespace Discv5.ENREndpoint.X86_64
open X86

theorem decodedImage : offsets.map (fun index => decode (Image.x86_64.drop index)) =
    instructions.map some := by
  decide +kernel

/-- The site's byte interval is wholly inside the linked symbol, and the
next's offset agrees with its independently checked instruction length. -/
theorem encodedExtents :
    (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
      offsets.drop 1 ++ [Image.x86_64.length] := by
  decide +kernel

theorem fetch_site (base : Val) (s : Cpu) (i : Nat) (endImage : i < offsets.length)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offsets[i]) :
    fetch base s = some instructions[i]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : offsets[i] ∈ offsets := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = offsets[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) decodedImage
  have fit : i < instructions.length := endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, image]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

theorem Replay.append {base returnPC : Val} {s t u : Cpu} {a b : List Observation}
    (first : Replay base returnPC s a t) (second : Replay base returnPC t b u) :
    Replay base returnPC s (a ++ b) u := by
  induction first with
  | done => exact second
  | next running inside instruction _ ih => exact .next running inside instruction (ih second)

theorem Replay.prefix {base stop : Val} {s t u : Cpu} {full head : List Observation}
    (complete : Replay base stop s full t) (returned : t.rip = stop)
    (partialRun : Replay base stop s head u) :
    ∃ tail, full = head ++ tail ∧ Replay base stop u tail t := by
  induction complete generalizing u head with
  | done =>
    cases partialRun with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ before _ _ => exact False.elim (before returned)
  | next live before decoded rest ih =>
    cases partialRun with
    | done => exact ⟨_, rfl, .next live before decoded rest⟩
    | next _ _ otherDecoded otherRest =>
      cases Option.some.inj (decoded.symm.trans otherDecoded)
      obtain ⟨tail, h, suffix⟩ := ih returned otherRest
      exact ⟨tail, congrArg (List.cons _) h, suffix⟩

theorem Replay.unique {base stop : Val} {s t u : Cpu} {a b : List Observation}
    (left : Replay base stop s a t) (right : Replay base stop s b u)
    (first : t.rip = stop) (second : u.rip = stop) :
    t = u ∧ a = b := by
  obtain ⟨tail, h, suffix⟩ := left.prefix first right
  cases suffix with
  | done => exact ⟨rfl, by simpa using h⟩
  | next _ before _ _ => exact False.elim (before second)

end Discv5.ENREndpoint.X86_64
