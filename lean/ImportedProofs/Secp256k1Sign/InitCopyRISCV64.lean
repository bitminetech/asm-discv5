import ImportedProofs.Secp256k1Sign.InitTransfer
import Equal.Discv5CopyRISCV64

namespace Discv5.Init.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.Copy.RISCV64
open Discv5.LoadBE.RISCV64 (Machine)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem copied_byte {p : Placement} {s : Machine} {a : Address} {n j : Nat} (h : j < n) :
    (inputBytes p s n a)[j]? = some (window (virtualMemory p s) a j) := by
  unfold window
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [inputBytes]
    | succ j =>
      rw [inputBytes, List.getElem?_cons_succ, ih (by omega)]
      simp only [BitVec.add_assoc, BitVec.ofNat_add]
      rw [BitVec.add_comm (1#64)]

theorem copy_completed {n : Nat} {p : Placement} {base : Address} {s t : Machine} {tr : List Access}
    (entry : Entry p base s) (run : Discv5.Copy.RISCV64.Call base s t tr)
    (length : (count s).toNat = n) :
    Transfer n p.physical (virtualMemory p s) (virtualMemory p t) (pointer s) (sourcePointer s) := by
  have moved := (_root_.RISCV64.discv5_copy.equal.reference p base s t tr entry run).1
  have safe := _root_.RISCV64.discv5_copy.equal.memorySafety p base s t tr entry run
  constructor
  · intro j hj
    have bound : j < (count s).toNat := by omega
    change inputBytes p t (count s).toNat (pointer s) = inputBytes p s (count s).toNat (sourcePointer s) at moved
    have eq := congrArg (fun xs : List (BitVec 8) => xs[j]?) moved
    simp only [copied_byte bound,Option.some.injEq] at eq
    exact eq
  · intro a off
    have outside : ¬outputBacking p s (p.physical a).toNat := by
      rintro ⟨j,hj,eq⟩
      change j < (count s).toNat at hj
      exact off j (by omega) (BitVec.eq_of_toNat_eq eq)
    unfold virtualMemory
    exact congrArg (fun b => b.getD 0) (safe.2.2.2.1 _ outside)

variable {n : Nat} {p : Placement} {base : Address} {s t u : Machine} {tr : List Access} {root : Address}

def Copied (n : Nat) (p : Placement) (base : Address) (s t : Machine) (tr : List Access) : Prop :=
  Discv5.Copy.RISCV64.Call base s t tr ∧ tr.length = 7 * n + 2 ∧
    Transfer n p.physical (virtualMemory p s) (virtualMemory p t) (pointer s) (sourcePointer s)

theorem copy_run (entry : Entry p base s) (length : (count s).toNat = n) :
    ∃ t tr, Copied n p base s t tr := by
  obtain ⟨t,tr,run,len⟩ := (_root_.RISCV64.discv5_copy.equal.termination p base s entry).1
  change tr.length = 7 * (count s).toNat + 2 at len
  rw [length] at len
  exact ⟨t,tr,run,len,copy_completed entry run length⟩

theorem copy_pair (left : Entry p base s) (right : Entry p base u)
    (same : SamePublic s u) (length : (count s).toNat = n)
    (other : (count u).toNat = n) :
    ∃ t v tr, Copied n p base s t tr ∧ Copied n p base u v tr := by
  obtain ⟨t,one,first⟩ := copy_run left length
  obtain ⟨v,two,second⟩ := copy_run right other
  have eq := (_root_.RISCV64.discv5_copy.equal.publicTrace p base s u t v one two
    left right same first.1 second.1).1
  exact ⟨t,v,one,first,eq.symm ▸ second⟩

end Discv5.Init.RISCV64
