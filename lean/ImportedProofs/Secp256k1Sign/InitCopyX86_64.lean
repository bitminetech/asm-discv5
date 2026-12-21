import ImportedProofs.Secp256k1Sign.InitTransfer
import Equal.Discv5CopyX86_64

namespace Discv5.Init.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.Copy.X86_64
open X86

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem copied_byte {m : Mem} {a : Address} {n j : Nat} (h : j < n) :
    (readBytes m a n)[j]? = some (window (m.read) a j) := by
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

theorem copy_completed {n : Nat} {g : Grants} {s t : Cpu} {tr : List Observation}
    (entry : Entry g s) (run : Completed s t tr)
    (length : s.regs.rdx.toNat = n) :
    Transfer n id s.mem.read t.mem.read s.regs.rdi s.regs.rsi := by
  have moved := (_root_.X86_64.discv5_copy.equal.reference g s t tr entry run).1
  have safe := _root_.X86_64.discv5_copy.equal.memorySafety g s t tr entry run
  constructor
  · intro j hj
    have bound : j < s.regs.rdx.toNat := by omega
    unfold Copy.reference at moved
    have eq := congrArg (fun xs : List (BitVec 8) => xs[j]?) moved
    simp only [copied_byte bound,Option.some.injEq] at eq
    exact eq
  · intro a off
    apply safe.2
    rintro ⟨lo,hi⟩
    change s.regs.rdi.toNat ≤ a.toNat at lo
    change a.toNat < s.regs.rdi.toNat + s.regs.rdx.toNat at hi
    apply off (a.toNat - s.regs.rdi.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    simp only [id,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

variable {n : Nat} {g h : Grants} {s t u : Cpu} {tr : List Observation} {root : Address}

def Copied (n : Nat) (s t : Cpu) (tr : List Observation) : Prop :=
  Completed s t tr ∧ tr.length = n + 4 ∧
    Transfer n id s.mem.read t.mem.read s.regs.rdi s.regs.rsi

theorem copy_run (entry : Entry g s) (length : s.regs.rdx.toNat = n) :
    ∃ t tr, Copied n s t tr := by
  obtain ⟨t,tr,run,_,len⟩ := (_root_.X86_64.discv5_copy.equal.termination g s entry).1
  rw [length] at len
  exact ⟨t,tr,run,len,copy_completed entry run length⟩

theorem copy_pair (left : Entry g s) (right : Entry h u)
    (same : PublicEq s u) (length : s.regs.rdx.toNat = n)
    (other : u.regs.rdx.toNat = n) :
    ∃ t v tr, Copied n s t tr ∧ Copied n u v tr := by
  obtain ⟨t,one,first⟩ := copy_run left length
  obtain ⟨v,two,second⟩ := copy_run right other
  have eq := (_root_.X86_64.discv5_copy.equal.publicTrace g h s u t v one two
    left right same first.1 second.1).1
  exact ⟨t,v,one,first,eq.symm ▸ second⟩

end Discv5.Init.X86_64
