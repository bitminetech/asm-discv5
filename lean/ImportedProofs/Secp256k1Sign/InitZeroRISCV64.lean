import ImportedProofs.Secp256k1Sign.InitTransfer
import Proofs.Discv5ZeroRISCV64Presence
import Equal.Discv5ZeroRISCV64

namespace Discv5.Init.RISCV64

open Discv5.Baseline (Address)
open Discv5.Zero.RISCV64
open Discv5.StoreBE.RISCV64 (Placement pointer link virtualMemory)
open Discv5.LoadBE.RISCV64 (Machine)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem zero_completed {n : Nat} {p : Placement} {ram : Address → Prop} {base : Address}
    {s t : Machine} {tr : List Access} (entry : Entry p ram base s) (run : Completed base s t tr)
    (length : (count s).toNat = n) :
    Cleared n p.physical (virtualMemory p s) (virtualMemory p t) (pointer s) := by
  subst n
  have result := (_root_.RISCV64.discv5_zero.equal.reference p ram base s t tr entry run).2
  have frame := (_root_.RISCV64.discv5_zero.equal.memorySafety p ram base s t tr entry run).2.2
  constructor
  · intro i hi
    have bound := offset_bounds (n := (count s).toNat) (dst := pointer s) entry.outputValid hi
    change virtualMemory p t _ = _
    rw [result _ bound,Zero.reference,if_pos bound]
  · intro a off
    have outside : ¬Backing p s (p.physical a).toNat := by
      rintro ⟨j,hj,eq⟩
      exact off j hj (BitVec.eq_of_toNat_eq eq)
    exact congrArg (fun b => b.getD 0) (frame _ outside)

variable {n : Nat} {ram : Address → Prop} {p : Placement} {base : Address} {s t u : Machine} {tr : List Access} {root : Address}

def Zeroed (n : Nat) (p : Placement) (base : Address) (s t : Machine) (tr : List Access) : Prop :=
  Completed base s t tr ∧ tr.length = 5 * n + 2 ∧
    Cleared n p.physical (virtualMemory p s) (virtualMemory p t) (pointer s)

theorem zero_run (entry : Entry p ram base s) (length : (count s).toNat = n) :
    ∃ t tr, Zeroed n p base s t tr := by
  obtain ⟨t,tr,run,len,_⟩ := _root_.RISCV64.discv5_zero.equal.termination p ram base s entry
  rw [length] at len
  exact ⟨t,tr,run,len,zero_completed entry run length⟩

theorem zero_pair (left : Entry p ram base s) (right : Entry p ram base u)
    (same : PublicEq s u) (length : (count s).toNat = n)
    (other : (count u).toNat = n) :
    ∃ t v tr, Zeroed n p base s t tr ∧ Zeroed n p base u v tr := by
  obtain ⟨t,one,first⟩ := zero_run left length
  obtain ⟨v,two,second⟩ := zero_run right other
  have eq := (_root_.RISCV64.discv5_zero.equal.publicTrace p ram base s u t v one two
    left right same first.1 second.1)
  exact ⟨t,v,one,first,eq.symm ▸ second⟩

end Discv5.Init.RISCV64
