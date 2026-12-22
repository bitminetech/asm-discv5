import ImportedProofs.Secp256k1Sign.WhoCopy
import ImportedProofs.Secp256k1Sign.RecordChangeCopyX86_64

namespace Discv5.OnWhoareyou.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.Copy.X86_64
open X86

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

open private copied_byte from ImportedProofs.Secp256k1Sign.RecordChangeCopyX86_64

theorem copy_effect {n : Nat} {g : Grants} {s t : Cpu} {tr : List Observation}
    (entry : Entry g s) (run : Completed s t tr)
    (length : s.regs.rdx.toNat = n) :
    Copied id s.mem.read t.mem.read s.regs.rdi s.regs.rsi n := by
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

theorem copy_pair {g f : Grants} {s t : Cpu}
    (a : Entry g s) (b : Entry f t) (same : PublicEq s t) :
    ∃ (u v : Cpu) (xs : List Observation), Completed s u xs ∧ Completed t v xs ∧
      u.regs.rax = s.regs.rdi + s.regs.rdx ∧ v.regs.rax = t.regs.rdi + t.regs.rdx ∧
      xs.length = s.regs.rdx.toNat + 4 := by
  have eq := _root_.X86_64.discv5_copy.equal
  obtain ⟨u,xs,first,_,limit⟩ := (eq.termination g s a).1
  obtain ⟨v,ys,second,_⟩ := (eq.termination f t b).1
  have joined := (eq.publicTrace g f s t u v xs ys a b same first second).1
  exact ⟨u,v,xs,first,joined.symm ▸ second,
    (eq.reference g s u xs a first).2,
    (eq.reference f t v ys b second).2,limit⟩

end Discv5.OnWhoareyou.X86_64
