import Requirements.Discv5ShellEndpointARM64
import Proofs.Discv5ENREndpointARM64Steps

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)

abbrev RawFrame := Discv5.ENREndpoint.ARM64.Frame

theorem loaded_after {profile : Profile} {s : State} {m : Memory}
    (entry : Entry profile s) (frame : RawFrame (output s) s.mem m) :
    ImageLoaded profile s.pc m := by
  intro site
  obtain ⟨aligned, exec, code⟩ := entry.imageLoaded site
  have bytes (i : Nat) (fit : i < 4) :
      m.cells (sitePC s.pc site + BitVec.ofNat 64 i) =
        s.mem.cells (sitePC s.pc site + BitVec.ofNat 64 i) := by
    apply frame.1
    apply entry.codeApart
    refine ⟨4 * site.val + i, by have h := site.isLt; omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  exact ⟨aligned, (allPerm_same _ _ _ bytes).trans exec, (read32_same _ bytes).trans code⟩

theorem fetch_at {profile : Profile} {base : Address} {m : Memory}
    (loaded : ImageLoaded profile base m) (site : Fin 34) :
    (program profile base).fetchMem m (sitePC base site) = some (instructions profile)[site.val]! := by
  obtain ⟨aligned, exec, code⟩ := loaded site
  have wi : site.val < (words profile).length := by rw [word_count]; exact site.isLt
  have eq := congrArg List.length (image_decode profile)
  simp only [List.length_map] at eq
  have ii : site.val < (instructions profile).length := eq ▸ wi
  have decoded := congrArg (fun sequence : List (Option Instr) => sequence[site.val]?) (image_decode profile)
  simp only [List.getElem?_map, List.getElem?_eq_getElem wi,
    List.getElem?_eq_getElem ii, Option.map_some] at decoded
  have word := Option.some.inj decoded
  simp only [getElem!_pos, wi] at code
  have empty : (program profile base).externAt? (sitePC base site) = none := rfl
  simp only [Program.fetchMem, empty, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, code, word, getElem!_pos, ii]

theorem Completed.unique {profile : Profile} {base stop : Address}
    {s t v : State} {trace other : List Observation}
    (left : Completed profile base stop s trace t)
    (right : Completed profile base stop s other v) : t = v ∧ trace = other := by
  induction left generalizing other v with
  | returned done =>
    cases right with
    | returned => exact ⟨rfl, rfl⟩
    | next _ outside _ _ => exact False.elim (outside done)
  | next _ outside fetch _ ih =>
    cases right with
    | returned done => exact False.elim (outside done)
    | next _ _ fetched rest =>
      rw [fetch] at fetched
      obtain rfl := Option.some.inj fetched
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

inductive Segment (profile : Profile) (base stop : Address) : State → List Observation → State → Prop
  | nil (s : State) : Segment profile base stop s [] s
  | next {s t : State} {events : List Observation} {ins : Instr}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (fetch : (program profile base).fetchMem s.mem s.pc = some ins)
      (rest : Segment profile base stop ((program profile base).evalInst ins s) events t) :
      Segment profile base stop s (observe ins s :: events) t

theorem Segment.append {profile : Profile} {base stop : Address}
    {s t u : State} {before after : List Observation}
    (left : Segment profile base stop s before t) (right : Segment profile base stop t after u) :
    Segment profile base stop s (before ++ after) u := by
  induction left with
  | nil => exact right
  | next live inside fetch _ ih => exact .next live inside fetch (ih right)

theorem Segment.finish {profile : Profile} {base stop : Address}
    {s t : State} {events : List Observation} (path : Segment profile base stop s events t)
    (returned : t.pc = stop) : Completed profile base stop s events t := by
  induction path with
  | nil => exact .returned returned
  | next live inside fetch _ ih => exact .next live inside fetch (ih returned)

theorem retire {profile : Profile} {s current next : State} (entry : Entry profile s)
    (site : Fin 34) (pc : current.pc = sitePC s.pc site)
    (live : current.status = .Running) (frame : RawFrame (output s) s.mem current.mem)
    (semantics : (program profile s.pc).evalInst (instructions profile)[site.val]! current = next) :
    Segment profile s.pc (continuation s) current [observe (instructions profile)[site.val]! current] next := by
  have nonret : current.pc ≠ continuation s := by
    intro same
    exact entry.returnOutside ⟨4 * site.val, by have h := site.isLt; omega, same.symm.trans pc⟩
  have fetch : (program profile s.pc).fetchMem current.mem current.pc = some (instructions profile)[site.val]! := by
    rw [pc]
    exact fetch_at (loaded_after entry frame) site
  exact .next live nonret fetch (semantics ▸ .nil _)

end Discv5.ShellEndpoint.ARM64
