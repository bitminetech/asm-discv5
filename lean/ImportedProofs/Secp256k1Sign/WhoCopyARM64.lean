import ImportedProofs.Secp256k1Sign.WhoCopy
import ImportedProofs.Secp256k1Sign.RecordChangeCopyARM64

namespace Discv5.OnWhoareyou.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.Copy.ARM64
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

open private copied_byte from ImportedProofs.Secp256k1Sign.RecordChangeCopyARM64

theorem copy_effect {n : Nat} {s t : State} {tr : List Observation}
    (entry : Entry s) (run : Completed s t tr)
    (length : size s = n) :
    Copied id s.mem.read8 t.mem.read8 (destination s) (source s) n := by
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

theorem copy_pair {s t : State}
    (a : Entry s) (b : Entry t) (same : PublicEq s t) :
    ∃ (u v : State) (xs : List Observation), Completed s u xs ∧ Completed t v xs ∧
      destination u = destination s + BitVec.ofNat 64 (size s) ∧ destination v = destination t + BitVec.ofNat 64 (size t) ∧
      xs.length ≤ 5 * size s + 4 := by
  have eq := _root_.ARM64.discv5_copy.equal
  obtain ⟨u,xs,first,_,_,limit,_⟩ := eq.termination s a
  obtain ⟨v,ys,second,_⟩ := eq.termination t b
  have joined := (eq.publicTrace s t u v xs ys a b same first second).1
  exact ⟨u,v,xs,first,joined.symm ▸ second,
    (eq.reference s u xs a first).1,
    (eq.reference t v ys b second).1,limit⟩

end Discv5.OnWhoareyou.ARM64
