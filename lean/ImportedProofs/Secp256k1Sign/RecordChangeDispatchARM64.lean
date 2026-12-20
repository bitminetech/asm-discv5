import ImportedProofs.Secp256k1Sign.RecordChangeUpdateARM64

namespace Discv5.RecordChange.ARM64

open Discv5.EntrySet.ARM64

variable {s u : Arm64.State}

theorem entry_pair (left : Entry s) (right : Entry u)
    (same : SamePublic s u) :
    ∃ t v tr, Completed s t tr ∧ Completed u v tr ∧
      tr.length ≤ 6500 ∧ t.readReg64 .x0 = v.readReg64 .x0 := by
  obtain ⟨t,one,first,bound,_⟩ := _root_.ARM64.discv5_entry_set.equal.termination s left
  obtain ⟨v,two,second,_⟩ := _root_.ARM64.discv5_entry_set.equal.termination u right
  have agree := _root_.ARM64.discv5_entry_set.equal.disclosure s u t v one two
    left right same first second
  exact ⟨t,v,one,first,agree.1.symm ▸ second,bound,agree.2.1⟩

theorem endpoint_pair (left : SetEndpoint.ARM64.Entry s) (right : SetEndpoint.ARM64.Entry u)
    (same : SetEndpoint.ARM64.SamePublic s u) :
    ∃ t v tr, SetEndpoint.ARM64.Completed s t tr ∧ SetEndpoint.ARM64.Completed u v tr ∧
      tr.length ≤ 13200 ∧ t.readReg64 .x0 = v.readReg64 .x0 := by
  obtain ⟨t,one,first,bound,_⟩ := _root_.ARM64.discv5_set_endpoint.equal.termination s left
  obtain ⟨v,two,second,_⟩ := _root_.ARM64.discv5_set_endpoint.equal.termination u right
  have agree := _root_.ARM64.discv5_set_endpoint.equal.disclosure s u t v one two
    left right same first second
  exact ⟨t,v,one,first,agree.1.symm ▸ second,bound,agree.2.1⟩

end Discv5.RecordChange.ARM64
