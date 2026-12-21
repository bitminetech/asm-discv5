import ImportedProofs.Secp256k1Sign.InitTransfer
import Equal.Discv5CopyARM64

namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.Copy.ARM64
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem copied_byte {m : Memory} {a : Address} {n j : Nat} (h : j < n) :
    (readBytes m a n)[j]? = some (window (m.read8) a j) := by
  unfold window
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [readBytes]
    | succ j =>
      rw [readBytes, List.getElem?_cons_succ, ih (by omega)]
      simp only [BitVec.add_assoc, BitVec.ofNat_add]
      rw [show (1 : Address) = 1#64 from rfl,BitVec.add_comm (1#64)]

theorem copy_completed {n : Nat} {s t : State} {tr : List Observation}
    (entry : Entry s) (run : Completed s t tr)
    (length : size s = n) :
    Transfer n id s.mem.read8 t.mem.read8 (destination s) (source s) := by
  have moved := (_root_.ARM64.discv5_copy.equal.reference s t tr entry run).2
  have safe := _root_.ARM64.discv5_copy.equal.memorySafety s t tr entry run
  constructor
  · intro j hj
    have bound : j < size s := by omega
    unfold Copy.reference at moved
    have eq := congrArg (fun xs : List (BitVec 8) => xs[j]?) moved
    simp only [copied_byte bound,Option.some.injEq] at eq
    exact eq
  · intro a off
    have outside : ¬Within (destination s) (size s) a := by
      rintro ⟨i,hi,eq⟩
      exact off i (by omega) eq
    simp only [Memory.read8,safe.2.1 a outside]

variable {n : Nat} {s t u : State} {tr : List Observation} {root : Address}

def Copied (n : Nat) (s t : State) (tr : List Observation) : Prop :=
  Completed s t tr ∧ tr.length = 6 * (n / 8) + 5 * (n % 8) + 4 ∧
    Transfer n id s.mem.read8 t.mem.read8 (destination s) (source s)

theorem copy_run (entry : Entry s) (length : size s = n) :
    ∃ t tr, Copied n s t tr := by
  obtain ⟨t,tr,run,_,len,_⟩ := (_root_.ARM64.discv5_copy.equal.termination s entry)
  rw [length] at len
  exact ⟨t,tr,run,len,copy_completed entry run length⟩

theorem copy_pair (left : Entry s) (right : Entry u)
    (same : PublicEq s u) (length : size s = n)
    (other : size u = n) :
    ∃ t v tr, Copied n s t tr ∧ Copied n u v tr := by
  obtain ⟨t,one,first⟩ := copy_run left length
  obtain ⟨v,two,second⟩ := copy_run right other
  have eq := (_root_.ARM64.discv5_copy.equal.publicTrace s u t v one two
    left right same first.1 second.1).1
  exact ⟨t,v,one,first,eq.symm ▸ second⟩

end Discv5.Init.ARM64
