import Proofs.Discv5SessionPutRISCV64PatchWalk

namespace Discv5.SessionPut.RISCV64

open LeanRV64D
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (patchRAM)

theorem Replay.split_append {base stop : Address} {s t : Machine} {head tail : List Access}
    (run : Replay base stop s (head ++ tail) t) :
    ∃ middle, Replay base stop s head middle ∧ Replay base stop middle tail t := by
  induction head generalizing s with
  | nil => exact ⟨s, .done s, run⟩
  | cons event previous ih =>
    cases run with
    | next active step rest =>
      obtain ⟨middle, first, second⟩ := ih rest
      exact ⟨middle, .next active step first, second⟩

theorem Replay.same_end {base stop : Address} {s t u : Machine} {events : List Access}
    (left : Replay base stop s events t) (right : Replay base stop s events u) :
    t = u := by
  induction left generalizing u with
  | done => cases right; rfl
  | next _ step _ ih =>
    cases right with
    | next _ other tail =>
      obtain ⟨_, rfl⟩ := step.unique other
      exact ih tail

structure PatchSegment (p : Placement) (initial : Machine) (base : Address)
    (s : Machine) (events : List Access) (t : Machine) : Prop where
  raw : Replay base (link initial) s events t
  suffix : ∀ {middle : Machine} {head tail : List Access}, events = head ++ tail →
    Replay base (link initial) s head middle →
    ∀ phys value, Peer p initial base phys →
    Replay base (link initial) (patchRAM middle phys value) tail (patchRAM t phys value)

theorem PatchWalk.segment {p : Placement} {initial s t : Machine} {base : Address} {events : List Access}
    (run : PatchWalk p initial base s events t) :
    PatchSegment p initial base s events t := by
  refine ⟨run.raw, ?_⟩
  induction run with
  | done s =>
    intro middle head tail eq prefixRun phys value _
    have lengths : head.length = 0 ∧ tail.length = 0 := by
      have lens := congrArg List.length eq
      simp only [List.length_nil, List.length_append] at lens
      omega
    obtain rfl := List.length_eq_zero_iff.mp lengths.1
    obtain rfl := List.length_eq_zero_iff.mp lengths.2
    cases prefixRun
    exact .done _
  | @next s before final e rest first patched more ih =>
    intro middle head tail eq prefixRun phys value peer
    cases prefixRun with
    | done =>
      change e :: rest = tail at eq
      rw [← eq]
      exact (patched _ _ peer).append (more.patch_all peer value)
    | @next s other final e head active step steps =>
      cases first with
      | next _ original empty =>
        cases empty
        obtain ⟨rfl, rfl⟩ := original.unique step
        exact ih (List.cons.inj eq).2 steps phys value peer

theorem PatchSegment.one {p : Placement} {initial s t : Machine} {base : Address} {e : Access}
    (run : Replay base (link initial) s [e] t)
    (patched : ∀ phys value, Peer p initial base phys →
      Replay base (link initial) (patchRAM s phys value) [e] (patchRAM t phys value)) :
    PatchSegment p initial base s [e] t :=
  (PatchWalk.one run patched).segment

theorem PatchSegment.done {p : Placement} {initial : Machine} {base : Address} (s : Machine) :
    PatchSegment p initial base s [] s := (PatchWalk.done s).segment

theorem PatchSegment.patch_all {p : Placement} {initial s t : Machine} {base phys : Address}
    {events : List Access} (part : PatchSegment p initial base s events t)
    (peer : Peer p initial base phys) (value : BitVec 8) :
    Replay base (link initial) (patchRAM s phys value) events (patchRAM t phys value) :=
  part.suffix rfl (.done _) phys value peer

theorem PatchSegment.append {p : Placement} {initial s t u : Machine}
    {base : Address} {a b : List Access}
    (left : PatchSegment p initial base s a t) (right : PatchSegment p initial base t b u) :
    PatchSegment p initial base s (a ++ b) u := by
  refine ⟨left.raw.append right.raw, ?_⟩
  intro middle head tail order prefixRun phys value peer
  by_cases fits : head.length ≤ a.length
  · let rest := a.drop head.length
    have headEq : a.take head.length = head := by
      calc
        a.take head.length = (a ++ b).take head.length := (List.take_append_of_le_length fits).symm
        _ = (head ++ tail).take head.length := congrArg (List.take head.length) order
        _ = head := List.take_left
    have leftOrder : a = head ++ rest := by
      rw [← headEq]
      exact (List.take_append_drop ..).symm
    have tailOrder : tail = rest ++ b := List.append_cancel_left
      (by simpa only [leftOrder, List.append_assoc] using order.symm)
    rw [tailOrder]
    exact (left.suffix leftOrder prefixRun _ _ peer).append (right.patch_all peer value)
  · let rest := head.drop a.length
    have headEq : head.take a.length = a := by
      calc
        head.take a.length = (head ++ tail).take a.length := (List.take_append_of_le_length (by omega)).symm
        _ = (a ++ b).take a.length := congrArg (List.take a.length) order.symm
        _ = a := List.take_left
    have headOrder : head = a ++ rest := by
      rw [← headEq]
      exact (List.take_append_drop ..).symm
    have rightOrder : b = rest ++ tail := List.append_cancel_left
      (by simpa only [headOrder, List.append_assoc] using order)
    rw [headOrder] at prefixRun
    obtain ⟨atSplit, first, second⟩ := prefixRun.split_append
    have same := first.same_end left.raw
    subst atSplit
    exact right.suffix rightOrder second _ _ peer

end Discv5.SessionPut.RISCV64
