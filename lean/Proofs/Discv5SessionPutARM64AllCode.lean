import Proofs.Discv5SessionPutARM64WriteEventLoans
import Proofs.Discv5SessionPutARM64PolicyEvents
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 16384

def TraceCode (base : Address) (a : State) (e : Access) : Prop :=
  (∃ i : Site, e.pc = sitePC base i) ∨
  (∀ i < 4, Discv5.SessionFind.ARM64.CodeRegion (findEntryProxy base a) (e.pc+BitVec.ofNat 64 i)) ∨
  (∀ i < 4, Discv5.Copy.ARM64.Within (sitePC base (38 : Site)+(-7112#64)) 48 (e.pc+BitVec.ofNat 64 i))

theorem entry_trace_code {base stop : Address} {a b za zb : State} {trace : List Access}
    (pc : a.pc = sitePC base (0 : Site))
    (loans : EntryEventLoans base stop a b trace za zb) : ∀ e ∈ trace, TraceCode base a e := by
  obtain ⟨ta,tb,wa,wb,head,mid,tail,eq,ra,rb,ma,mb,pcta,pctb,_,_,_,ea,eb,prior,copies,tailEq,tailEqB,readyA,readyB,_,_,_,_⟩ := loans
  obtain ⟨va,vb,ua,ub,head1,mid1,tail1,eq1,rva,rvb,pcva,pcvb,_,_,_,mva,mvb,eua,eub,_,find,first,setup1⟩ := prior
  obtain ⟨fa,fb,head0,tail0,eq0,rfa,rfb,headEq,pcfa,pcfb,_,_,_,_,_,_,_,_,_,find,truth⟩ := find
  obtain ⟨sa,sb,xa,part,scan,setup,et,ep,_,_,doneA,doneB,grants,selectA,selectB,selectRead,_,setupEq⟩ := find
  obtain ⟨ca,cb,caeq,cbeq,grantA,grantB,_,_,_,_⟩ := first
  obtain ⟨da,db,daeq,dbeq,grantC,grantD,_,_,_,_⟩ := copies
  intro e he
  rw [eq,eq1,eq0,headEq,et,ep,setupEq,caeq,setup1,daeq] at he
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  simp only [or_assoc] at he
  rcases he with h | h | rfl | h | h | rfl | rfl | rfl | rfl | h | rfl | rfl | rfl | rfl | h | h
  · exact Or.inl (prologue_events_code a base pc e h)
  · exact Or.inl ((arg_events_loans base 0 8 (by decide) e h).2.2)
  · left; exact ⟨15,by simpa [observe,Discv5.SessionFind.ARM64.observe] using pcfa⟩
  · right; left
    intro i hi
    have code := (grants e h).1.1 i hi
    simpa [Discv5.SessionFind.ARM64.CodeRegion,Discv5.SessionFind.ARM64.callerCode,
      Discv5.SessionFind.ARM64.calleeCode,linkedFind,findEntryProxy,State.setPC,State.writeReg64,pcfa] using code
  · exact Or.inl ((selectA e h).1)
  · exact Or.inl ⟨35,rfl⟩
  · exact Or.inl ⟨36,rfl⟩
  · exact Or.inl ⟨37,rfl⟩
  · left; exact ⟨38,by simpa [observe,Discv5.SessionFind.ARM64.observe] using pcva⟩
  · right; right
    intro i hi
    have code := (grantA e h).1 i hi
    simpa [State.setPC,State.writeReg64,pcva] using code.1
  · exact Or.inl ⟨39,rfl⟩
  · exact Or.inl ⟨40,rfl⟩
  · exact Or.inl ⟨41,rfl⟩
  · left; exact ⟨42,by simpa [observe,Discv5.SessionFind.ARM64.observe] using pcta⟩
  · right; right
    intro i hi
    have code := (grantC e h).1 i hi
    have target : sitePC base (42 : Site)+(-7128#64) = sitePC base (38 : Site)+(-7112#64) := by simp [sitePC]; bv_omega
    simpa only [State.setPC,State.writeReg64,pcta,target] using code.1
  · exact Or.inl (write_events_code base wa e (tailEq ▸ h))
end Discv5.SessionPut.ARM64
