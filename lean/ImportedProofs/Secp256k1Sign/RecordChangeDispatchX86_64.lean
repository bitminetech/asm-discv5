import ImportedProofs.Secp256k1Sign.RecordChangeUpdateX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.EntrySet.X86_64

variable {s u : X86.Cpu} {g h : Grants}

theorem entry_pair (left : Entry g s) (right : Entry h u)
    (same : SamePublic s u) :
    ∃ t v tr, Completed s t tr ∧ Completed u v tr ∧
      tr.length ≤ 6500 ∧ t.regs.rax = v.regs.rax := by
  obtain ⟨t,one,first,bound,_⟩ := _root_.X86_64.discv5_entry_set.equal.termination.1 g s left
  obtain ⟨v,two,second,_⟩ := _root_.X86_64.discv5_entry_set.equal.termination.1 h u right
  have agree := _root_.X86_64.discv5_entry_set.equal.disclosure g h s u t v one two
    left right same first second
  exact ⟨t,v,one,first,agree.1.symm ▸ second,bound,agree.2.1⟩

theorem endpoint_pair (left : SetEndpoint.X86_64.Entry g s) (right : SetEndpoint.X86_64.Entry h u)
    (same : SetEndpoint.X86_64.SamePublic s u) :
    ∃ t v tr, SetEndpoint.X86_64.Completed g s t tr ∧ SetEndpoint.X86_64.Completed h u v tr ∧
      tr.length ≤ 13200 ∧ t.regs.rax = v.regs.rax := by
  obtain ⟨t,one,first,bound,_⟩ := SetEndpoint.X86_64.execution_raw left
  obtain ⟨v,two,second,_⟩ := SetEndpoint.X86_64.execution_raw right
  have agree := _root_.X86_64.discv5_set_endpoint.equal.disclosure g h s u t v one two
    left right same first second
  exact ⟨t,v,one,first,agree.1.symm ▸ second,bound,agree.2.1⟩

end Discv5.RecordChange.X86_64
