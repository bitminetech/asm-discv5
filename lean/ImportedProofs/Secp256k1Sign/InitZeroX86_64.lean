import ImportedProofs.Secp256k1Sign.InitTransfer
import Equal.Discv5ZeroX86_64

namespace Discv5.Init.X86_64

open Discv5.Baseline (Address)
open Discv5.Zero.X86_64
open X86

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem zero_completed {n : Nat} {g : Grants} {s t : Cpu} {tr : List Observation}
    (entry : Entry g s) (run : Completed s t tr) (length : s.regs.rsi.toNat = n) :
    Cleared n id s.mem.read t.mem.read s.regs.rdi := by
  subst n
  exact Cleared.of_result entry.outputValid
    (_root_.X86_64.discv5_zero.equal.reference g s t tr entry run).2

variable {n : Nat} {g h : Grants} {s t u : Cpu} {tr : List Observation} {root : Address}

def Zeroed (n : Nat) (s t : Cpu) (tr : List Observation) : Prop :=
  Completed s t tr ∧ tr.length = n + 5 ∧
    Cleared n id s.mem.read t.mem.read s.regs.rdi

theorem zero_run (entry : Entry g s) (length : s.regs.rsi.toNat = n) :
    ∃ t tr, Zeroed n s t tr := by
  obtain ⟨t,tr,run,_,len⟩ := (_root_.X86_64.discv5_zero.equal.termination g s entry).1
  rw [length] at len
  exact ⟨t,tr,run,len,zero_completed entry run length⟩

theorem zero_pair (left : Entry g s) (right : Entry h u)
    (same : PublicEq s u) (length : s.regs.rsi.toNat = n)
    (other : u.regs.rsi.toNat = n) :
    ∃ t v tr, Zeroed n s t tr ∧ Zeroed n u v tr := by
  obtain ⟨t,one,first⟩ := zero_run left length
  obtain ⟨v,two,second⟩ := zero_run right other
  have eq := (_root_.X86_64.discv5_zero.equal.publicTrace g h s u t v one two
    left right same first.1 second.1)
  exact ⟨t,v,one,first,eq.symm ▸ second⟩

end Discv5.Init.X86_64
