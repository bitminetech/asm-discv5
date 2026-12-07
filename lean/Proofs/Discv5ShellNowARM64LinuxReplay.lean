import Proofs.Discv5ShellNowARM64LinuxMemory

namespace Discv5.ShellNow.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within Span slice)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)

theorem fetch_at (c : Completion) {base : Address} {m : Memory}
    (loaded : ImageLoaded base m) (site : Fin 17) :
    (program base c).fetchMem m (sitePC base site.val) = some instructions[site.val]! := by
  obtain ⟨aligned, exec, code⟩ := loaded site
  have decodeOne : ∀ i : Fin 17, decode words[i.val]! = some instructions[i.val]! := by decide +kernel
  have absent : (program base c).externAt? (sitePC base site.val) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, code, decodeOne site]

theorem image_frame {s : State} {m : Memory} (entry : Entry s)
    (frame : Frame (buffer s) s.mem m) : ImageLoaded s.pc m := by
  intro site
  obtain ⟨aligned, exec, bytes⟩ := entry.imageLoaded site
  have safe (i : Nat) (fit : i < 4) :
      m.cells (sitePC s.pc site.val + BitVec.ofNat 64 i) =
        s.mem.cells (sitePC s.pc site.val + BitVec.ofNat 64 i) := by
    exact frame.1 _ (entry.codeApart _ (slice (show 4 * site.val + 4 ≤ 68 by have := site.isLt; omega) i fit))
  exact ⟨aligned, (allPerm_same _ _ _ safe).trans exec, (read32_same _ safe).trans bytes⟩

/-- A fetched instruction prefix, where every executed instruction remains
strictly before the first transfer to the return address. -/
inductive Prefix (base stop : Address) (c : Completion) : State → List Observation → State → Prop
  | empty (s : State) : Prefix base stop c s [] s
  | next {s t : State} {ins : Instr} {tail : List Observation}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (fetch : (program base c).fetchMem s.mem s.pc = some ins)
      (step : Prefix base stop c ((program base c).evalInst ins s) tail t) :
      Prefix base stop c s (observe c ins s :: tail) t

theorem Prefix.append {base stop : Address} {c : Completion} {s t u : State}
    {before after : List Observation}
    (head : Prefix base stop c s before t) (tail : Prefix base stop c t after u) :
    Prefix base stop c s (before ++ after) u := by
  induction head with
  | empty => exact tail
  | next live inside fetched _ ih => exact .next live inside fetched (ih tail)

theorem Prefix.returned {base stop : Address} {c : Completion} {s t : State} {events : List Observation}
    (path : Prefix base stop c s events t) (atReturn : t.pc = stop) : Returned base stop c s events t := by
  induction path with
  | empty => exact .done atReturn
  | next live inside fetched _ ih => exact .next live inside fetched (ih atReturn)

theorem Returned.unique {base stop : Address} {c : Completion} {s t u : State} {events other : List Observation}
    (left : Returned base stop c s events t) (right : Returned base stop c s other u) :
    t = u ∧ events = other := by
  induction left generalizing other u with
  | done atReturn =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next _ inside _ _ => exact False.elim (inside atReturn)
  | next _ inside fetched _ ih =>
    cases right with
    | done atReturn => exact False.elim (inside atReturn)
    | next _ _ fetchedOther suffix =>
      rw [fetched] at fetchedOther
      obtain rfl := Option.some.inj fetchedOther
      obtain ⟨rfl,rfl⟩ := ih suffix
      exact ⟨rfl,rfl⟩

theorem retire {initial current next : State} (c : Completion) (entry : Entry initial)
    (site : Fin 17) (atSite : current.pc = sitePC initial.pc site.val)
    (running : current.status = .Running) (frame : Frame (buffer initial) initial.mem current.mem)
    (step : (program initial.pc c).evalInst instructions[site.val]! current = next) :
    Prefix initial.pc (continuation initial) c current [observe c instructions[site.val]! current] next := by
  have before : current.pc ≠ continuation initial := by
    intro equal
    exact entry.returnOutside ⟨4 * site.val, by have := site.isLt; omega, equal.symm.trans atSite⟩
  have fetched : (program initial.pc c).fetchMem current.mem current.pc = some instructions[site.val]! := by
    rw [atSite]
    exact fetch_at c (image_frame entry frame) site
  exact .next running before fetched (step ▸ .empty _)

def quiet (s : State) (site : Nat) : Observation := ⟨sitePC s.pc site, none, none⟩

def kernelEvent (s : State) (c : Completion) : ClockEvent :=
  ⟨113, 1, buffer s, c.writes.map (fun (i, _) => buffer s + BitVec.ofNat 64 i.val)⟩

def trap (s : State) (c : Completion) : Observation := ⟨sitePC s.pc 4, none, some (kernelEvent s c)⟩
def loadSample (s : State) : Observation := ⟨sitePC s.pc 8, some (buffer s, 16), none⟩

end Discv5.ShellNow.ARM64.Linux
