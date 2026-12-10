import Requirements.Discv5ShellCloseARM64Linux
import Proofs.Discv5ShellEndpointARM64Words
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellClose.ARM64.Linux

open Arm64 Discv5.Baseline Discv5.ShellClose.Linux
open Discv5.ShellSockaddr.ARM64 (Within Span slice)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same slice_inside)

open Discv5.Bucket.ARM64 (write64_bytes write64_outside read64_write64)
open Discv5.Copy.ARM64 (writeBytes_perm)

def Frame (base : Address) (m n : Memory) : Prop :=
  (∀ a, ¬ Within base 8 a → n.cells a = m.cells a) ∧ ∀ a, n.perm a = m.perm a

theorem frame_write (base value : Address) (m : Memory) : Frame base m (m.write64 base value) := by
  exact ⟨fun a away => write64_outside m base a value away, fun a => by rw [write64_bytes, writeBytes_perm]⟩

theorem fetch_at (c : Completion) {base : Address} {m : Memory}
    (loaded : ImageLoaded base m) (site : Fin 10) :
    (program base c).fetchMem m (sitePC base site.val) = some instructions[site.val]! := by
  obtain ⟨aligned, exec, code⟩ := loaded site
  have decodeOne : ∀ i : Fin 10, decode words[i.val]! = some instructions[i.val]! := by decide +kernel
  have absent : (program base c).externAt? (sitePC base site.val) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, code, decodeOne site]

theorem image_frame {owned : Option Socket} {table : DescriptorTable} {s : State} {m : Memory}
    (entry : Entry owned table s)
    (frame : Frame (context s) s.mem m) : ImageLoaded s.pc m := by
  intro site
  obtain ⟨aligned, exec, bytes⟩ := entry.imageLoaded site
  have safe (i : Nat) (fit : i < 4) :
      m.cells (sitePC s.pc site.val + BitVec.ofNat 64 i) =
        s.mem.cells (sitePC s.pc site.val + BitVec.ofNat 64 i) := by
    apply frame.1
    intro hit
    exact entry.codeApart _ (slice (show 4 * site.val + 4 ≤ 40 by have := site.isLt; omega) i fit)
      (slice_inside (first := 0) (by decide : 0 + 8 ≤ 64) (by simpa using hit))
  exact ⟨aligned, (allPerm_same _ _ _ safe).trans exec, (read32_same _ safe).trans bytes⟩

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

theorem retire {owned : Option Socket} {table : DescriptorTable} {initial current next : State} (c : Completion) (entry : Entry owned table initial)
    (site : Fin 10) (atSite : current.pc = sitePC initial.pc site.val)
    (running : current.status = .Running) (frame : Frame (context initial) initial.mem current.mem)
    (step : (program initial.pc c).evalInst instructions[site.val]! current = next) :
    Prefix initial.pc (continuation initial) c current [observe instructions[site.val]! current] next := by
  have before : current.pc ≠ continuation initial := by
    intro equal
    exact entry.returnOutside ⟨4 * site.val, by have := site.isLt; omega, equal.symm.trans atSite⟩
  have fetched : (program initial.pc c).fetchMem current.mem current.pc = some instructions[site.val]! := by
    rw [atSite]
    exact fetch_at c (image_frame entry frame) site
  exact .next running before fetched (step ▸ .empty _)

end Discv5.ShellClose.ARM64.Linux
