import ImportedProofs.Secp256k1Sign.InitTransfer
import Equal.Discv5ZeroARM64

namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open Discv5.Zero.ARM64
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem zero_completed {n : Nat} {s t : State} {tr : List Observation}
    (entry : Entry s) (run : Completed s t tr) (length : size s = n) :
    Cleared n id s.mem.read8 t.mem.read8 (destination s) := by
  subst n
  exact Cleared.of_result entry.outputValid
    (_root_.ARM64.discv5_zero.equal.reference s t tr entry run).2

variable {n : Nat} {s t u : State} {tr : List Observation} {root : Address}

def Zeroed (n : Nat) (s t : State) (tr : List Observation) : Prop :=
  Completed s t tr ∧ tr.length = 5 * (n / 8) + 4 * (n % 8) + 4 ∧
    Cleared n id s.mem.read8 t.mem.read8 (destination s)

theorem zero_run (entry : Entry s) (length : size s = n) :
    ∃ t tr, Zeroed n s t tr := by
  obtain ⟨t,tr,run,len,_⟩ := (_root_.ARM64.discv5_zero.equal.termination s entry)
  rw [length] at len
  exact ⟨t,tr,run,len,zero_completed entry run length⟩

theorem zero_pair (left : Entry s) (right : Entry u)
    (same : PublicEq s u) (length : size s = n)
    (other : size u = n) :
    ∃ t v tr, Zeroed n s t tr ∧ Zeroed n u v tr := by
  obtain ⟨t,one,first⟩ := zero_run left length
  obtain ⟨v,two,second⟩ := zero_run right other
  have eq := (_root_.ARM64.discv5_zero.equal.publicTrace s u t v one two
    left right same first.1 second.1)
  exact ⟨t,v,one,first,eq.symm ▸ second⟩

end Discv5.Init.ARM64
