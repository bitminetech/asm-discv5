import Proofs.Discv5NodeAddX86_64FindReference
import Proofs.Discv5NodeFindX86_64Run

namespace Discv5.NodeFind.X86_64
open X86 Discv5.Baseline
open Discv5.NodeFind.X86_64
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def Positive (xs : List Discv5.NodeFind.X86_64.Access) : Prop :=
  ∀ e ∈ xs, 0 < e.length

private theorem site_positive (i : Discv5.NodeFind.X86_64.Site) :
    0 < (Discv5.NodeFind.X86_64.instructionAt i).len := by decide +revert

private theorem equal_site_positive (i : Discv5.NodeFind.X86_64.CalleeSite) :
    0 < (Discv5.Model.ByteEqual.X86_64.instructionAt i).len := by decide +revert

@[simp] private theorem positive_nil : Positive [] := by simp [Positive]
@[simp] private theorem positive_cons (e : Access) (xs : List Access) :
    Positive (e :: xs) ↔ 0 < e.length ∧ Positive xs := by simp [Positive]
@[simp] private theorem positive_append (xs ys : List Access) :
    Positive (xs ++ ys) ↔ Positive xs ∧ Positive ys := by simp [Positive, or_imp, forall_and]
@[simp] private theorem event_positive (base : Address) (i : Site) : 0 < (event base i).length :=
  site_positive i
@[simp] private theorem read_positive (base : Address) (i : Site) (p : Address) (w : Nat) :
    0 < (readEvent base i p w).length := site_positive i

private theorem blend_positive (base : Address) (sites : List CalleeSite) (reads : List DataRead) :
    Positive (blend base sites reads) := by
  induction sites generalizing reads with
  | nil => simp [blend]
  | cons i sites ih =>
    unfold blend
    split <;> simp [equal_site_positive, ih]

private theorem probe_positive (s : Cpu) (index : Nat) : Positive (probeTrace s index) := by
  unfold probeTrace
  split <;> simp [callEvent, compareEvents, blend_positive]

private theorem scan_positive (s : Cpu) (index count : Nat) : Positive (scanTrace s index count) := by
  induction count generalizing index with
  | zero => simp [scanTrace]
  | succ n ih =>
    unfold scanTrace
    split <;> simp [probe_positive, ih]

private theorem prologue_positive (s : Cpu) (n : Nat) : Positive (prologueTrace s n) := by
  induction n with
  | zero => simp [prologueTrace]
  | succ n ih => simp [prologueTrace, prologueEvent, ih]; split <;> decide

theorem find_trace_positive (s : Cpu) : Positive (fullTrace s) := by
  simp [fullTrace, prepareTrace, restoreTrace, prologue_positive, scan_positive]

end Discv5.NodeFind.X86_64
