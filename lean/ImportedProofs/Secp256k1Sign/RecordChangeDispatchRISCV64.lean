import ImportedProofs.Secp256k1Sign.RecordChangeUpdateRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Baseline (Address)

variable {s u : Machine} {p q : Placement} {base : Address}

theorem entry_pair (left : Entry p s base) (right : Entry q u base)
    (same : SamePublic p q s u) :
    ∃ t v tr, Completed base s t tr ∧ Completed base u v tr ∧
      tr.length ≤ 14504 ∧ t.regs.get? .x10 = v.regs.get? .x10 := by
  obtain ⟨t,one,first,bound,_⟩ := _root_.RISCV64.discv5_entry_set.equal.termination p s base left
  obtain ⟨v,two,second,_⟩ := _root_.RISCV64.discv5_entry_set.equal.termination q u base right
  have agree := _root_.RISCV64.discv5_entry_set.equal.disclosure p q s u base t v one two
    left right same first second
  exact ⟨t,v,one,first,agree.1.symm ▸ second,bound,agree.2⟩

theorem endpoint_pair (left : SetEndpoint.RISCV64.Entry p s base) (right : SetEndpoint.RISCV64.Entry q u base)
    (same : SetEndpoint.RISCV64.SamePublic p q s u) :
    ∃ t v tr, SetEndpoint.RISCV64.Completed p base s t tr ∧ SetEndpoint.RISCV64.Completed q base u v tr ∧
      tr.length ≤ 29089 ∧ t.regs.get? .x10 = v.regs.get? .x10 := by
  obtain ⟨t,one,first,bound,_⟩ := _root_.RISCV64.discv5_set_endpoint.equal.termination p s base left
  obtain ⟨v,two,second,_⟩ := _root_.RISCV64.discv5_set_endpoint.equal.termination q u base right
  have agree := _root_.RISCV64.discv5_set_endpoint.equal.disclosure p q s u base t v one two
    left right same first second
  exact ⟨t,v,one,first,agree.1.symm ▸ second,bound,agree.2.1⟩

end Discv5.RecordChange.RISCV64
