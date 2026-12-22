import ImportedProofs.Secp256k1Sign.WhoCopy
import ImportedProofs.Secp256k1Sign.RecordChangeCopyRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.Copy.RISCV64
open Discv5.LoadBE.RISCV64 (Machine)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

open private copied_byte from ImportedProofs.Secp256k1Sign.RecordChangeCopyRISCV64

theorem copy_effect {n : Nat} {p : Placement} {base : Address} {s t : Machine} {tr : List Access}
    (entry : Entry p base s) (run : Discv5.Copy.RISCV64.Call base s t tr)
    (length : (count s).toNat = n) :
    Copied p.physical (virtualMemory p s) (virtualMemory p t) (Discv5.Copy.RISCV64.pointer s) (sourcePointer s) n := by
  have moved := (_root_.RISCV64.discv5_copy.equal.reference p base s t tr entry run).1
  have safe := _root_.RISCV64.discv5_copy.equal.memorySafety p base s t tr entry run
  constructor
  · intro j hj
    have bound : j < (count s).toNat := by omega
    change inputBytes p t (count s).toNat (Discv5.Copy.RISCV64.pointer s) = inputBytes p s (count s).toNat (sourcePointer s) at moved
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

theorem copy_pair {p : Placement} {base : Address} {s t : Machine}
    (a : Entry p base s) (b : Entry p base t) (same : SamePublic s t) :
    ∃ (u v : Machine) (xs : List Access), Discv5.Copy.RISCV64.Call base s u xs ∧ Discv5.Copy.RISCV64.Call base t v xs ∧
      u.regs.get? .x10 = some (Discv5.Copy.RISCV64.pointer s + count s) ∧ v.regs.get? .x10 = some (Discv5.Copy.RISCV64.pointer t + count t) ∧
      xs.length = 7 * (output s).size + 2 := by
  have eq := _root_.RISCV64.discv5_copy.equal
  obtain ⟨u,xs,first,limit⟩ := (eq.termination p base s a).1
  obtain ⟨v,ys,second,_⟩ := (eq.termination p base t b).1
  have joined := (eq.publicTrace p base s t u v xs ys a b same first second).1
  exact ⟨u,v,xs,first,joined.symm ▸ second,
    (eq.reference p base s u xs a first).2,
    (eq.reference p base t v ys b second).2,limit⟩

end Discv5.OnWhoareyou.RISCV64
