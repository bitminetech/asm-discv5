import Proofs.Discv5ShellReceiveMacOSArm64BlockAccess

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation)

def RegisterOnly (xs : List Observation) :=
  ∀ o ∈ xs, o.read = none ∧ o.write = none

theorem RegisterOnly.append {xs ys : List Observation} (h : RegisterOnly xs) (k : RegisterOnly ys) :
    RegisterOnly (xs ++ ys) :=
  fun o m => (List.mem_append.mp m).elim (h o) (k o)

def ClockData (sp : Address) (o : Observation) :=
  (o.read = none ∨ o.read = some (sp+220,4) ∨ o.read = some (sp+216,8)) ∧ o.write = none

def ClockReads (sp : Address) (xs : List Observation) := ∀ o ∈ xs, ClockData sp o

theorem ClockReads.extend {sp : Address} {xs ys : List Observation}
    (h : ClockReads sp xs) (k : RegisterOnly ys) : ClockReads sp (xs ++ ys) := by
  intro o m
  rcases List.mem_append.mp m with m | m
  · exact h o m
  · exact ⟨.inl (k o m).1,(k o m).2⟩

end Discv5.ShellReceive.MacOS.ARM64
