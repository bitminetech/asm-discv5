import Proofs.Discv5SessionPutARM64DataHelpers
import Proofs.Discv5SessionPutARM64WriteSlot
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 16384

def EntryWriteRegion (base : Address) (s : State) (p : Address) : Prop :=
  Discv5.Copy.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 p ∨
  (Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains p ∨
  Discv5.Copy.ARM64.Within (selectedAtEntry s) 112 p

theorem entry_trace_write_regions {base stop : Address} {a b za zb : State} {trace : List Access}
    (loans : EntryEventLoans base stop a b trace za zb) :
    ∀ e ∈ trace, ∀ p w, e.write = some (p,w) →
      ∀ i < w, EntryWriteRegion base a (p+BitVec.ofNat 64 i) := by
  obtain ⟨ta,tb,wa,wb,head,mid,tail,eq,ra,rb,ma,mb,pcta,pctb,dst2,src2,size2,ea,eb,prior,copies,tailEq,tailEqB,readyA,readyB,_,_,_,_,k21,k22,k23,k28,spw⟩ := loans
  obtain ⟨va,vb,ua,ub,head1,mid1,tail1,eq1,rva,rvb,pcva,pcvb,dst1,src1,size1,mva,mvb,eua,eub,_,find,first,setup1⟩ := prior
  obtain ⟨fa,fb,head0,tail0,eq0,rfa,rfb,headEq,pcfa,pcfb,sp,a0,a1,a2,table,checked,ctx,_,_,find,truth⟩ := find
  obtain ⟨sa,sb,xa,part,scan,setup,et,ep,_,_,doneA,doneB,grants,selectA,selectB,selectRead,_,setupEq⟩ := find
  obtain ⟨ca,cb,caeq,cbeq,grantA,grantB,_,_,_,_⟩ := first
  obtain ⟨da,db,daeq,dbeq,grantC,grantD,_,_,_,_⟩ := copies
  have regionEq := find_entry_region_eq (base := base) sp a0 a1 a2 table
  intro e he p w access i hi
  rw [eq,eq1,eq0,headEq,et,ep,setupEq,caeq,setup1,daeq] at he
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  simp only [or_assoc] at he
  rcases he with h | h | rfl | h | h | rfl | rfl | rfl | rfl | h | rfl | rfl | rfl | rfl | h | h
  · exact Or.inl ((prologue_events_frame a base e h).2 p w access i hi)
  · have f := arg_events_loans base 0 8 (by decide) e h
    rw [f.2.1] at access; contradiction
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at access
  · right; left; rw [← regionEq.2]; exact ((grants e h).1.2.2.2 p w access).2 i hi
  · rw [(selectA e h).2.1] at access; contradiction
  · simp at access
  · simp at access
  · simp at access
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at access
  · right; right
    have z := (grantA e h).2.2 p w access i hi
    change Discv5.Copy.ARM64.Within (va.readReg64 .x0) (va.readReg64 .x2).toNat (p+BitVec.ofNat 64 i) ∧ _ at z
    rw [dst1,size1] at z
    obtain ⟨j,hj,point⟩ := z.1
    change j < 32 at hj
    exact ⟨j,by omega,point⟩
  · simp at access
  · simp at access
  · simp at access
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at access
  · right; right
    have z := (grantC e h).2.2 p w access i hi
    change Discv5.Copy.ARM64.Within (ta.readReg64 .x0) (ta.readReg64 .x2).toNat (p+BitVec.ofNat 64 i) ∧ _ at z
    rw [dst2,size2] at z
    obtain ⟨j,hj,point⟩ := z.1
    change j < 32 at hj
    refine ⟨32+j,by omega,?_⟩
    rw [point]
    simp only [BitVec.ofNat_add,BitVec.add_assoc]
  · right; right
    have z := tail_write_slot base wa e (tailEq ▸ h) p w access i hi
    rw [k23] at z
    exact z
end Discv5.SessionPut.ARM64
