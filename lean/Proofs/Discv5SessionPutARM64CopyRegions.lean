import Proofs.Discv5SessionPutARM64PolicyEvents
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def FirstCopyDataRegion (s : State) (p : Address) : Prop :=
  Discv5.Copy.ARM64.Within (s.readReg64 .x1) 32 p ∨
  Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 p

theorem actual_first_copy_regions {base stop : Address} {a b za zb : State} {trace : List Access}
    (loans : EntryEventLoans base stop a b trace za zb) :
    ∃ pre mid post : List Access, trace = pre ++ mid ++ post ∧
      ∀ e ∈ mid, ∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) →
        ∀ i < w, FirstCopyDataRegion a (p+BitVec.ofNat 64 i) := by
  obtain ⟨ta,tb,wa,wb,head,mid,tail,eq,ra,rb,ma,mb,pcta,pctb,_,_,_,ea,eb,prior,rest⟩ := loans
  obtain ⟨va,vb,ua,ub,head1,mid1,tail1,eq1,rva,rvb,pca,pcb,dst,src,size,mva,mvb,eua,eub,_,find,copies,setup⟩ := prior
  obtain ⟨ca,cb,caeq,cbeq,grantA,grantB,_,_,_,_⟩ := copies
  refine ⟨head1 ++ [observe va (.bl (-7112))],ca.map copyAccess,tail1 ++ mid ++ tail,?_,?_⟩
  · simp only [eq,eq1,caeq,List.append_assoc]
  · intro e he p w access i hi
    rcases access with read | write
    · have h := (grantA e he).2.1 p w read i hi
      left
      change Discv5.Copy.ARM64.Within (va.readReg64 .x1) (va.readReg64 .x2).toNat (p+BitVec.ofNat 64 i) ∧ _ at h
      rw [src,size] at h
      exact h.1
    · have h := (grantA e he).2.2 p w write i hi
      right
      change Discv5.Copy.ARM64.Within (va.readReg64 .x0) (va.readReg64 .x2).toNat (p+BitVec.ofNat 64 i) ∧ _ at h
      rw [dst,size] at h
      exact h.1
def SecondCopyDataRegion (s : State) (p : Address) : Prop :=
  Discv5.Copy.ARM64.Within (s.readReg64 .x2) 32 p ∨
  Discv5.Copy.ARM64.Within (selectedAtEntry s+32#64) 32 p

theorem actual_second_copy_regions {base stop : Address} {a b za zb : State} {trace : List Access}
    (loans : EntryEventLoans base stop a b trace za zb) :
    ∃ pre mid post : List Access, trace = pre ++ mid ++ post ∧
      ∀ e ∈ mid, ∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) →
        ∀ i < w, SecondCopyDataRegion a (p+BitVec.ofNat 64 i) := by
  obtain ⟨va,vb,ua,ub,head,mid,tail,eq,ra,rb,ma,mb,pca,pcb,dst,src,size,ea,eb,prior,copies,rest⟩ := loans
  obtain ⟨ca,cb,caeq,cbeq,grantA,grantB,_,_,_,_⟩ := copies
  refine ⟨head ++ [observe va (.bl (-7128))],ca.map copyAccess,tail,?_,?_⟩
  · simp only [eq,caeq,List.append_assoc]
  · intro e he p w access i hi
    rcases access with read | write
    · have h := (grantA e he).2.1 p w read i hi
      left
      change Discv5.Copy.ARM64.Within (va.readReg64 .x1) (va.readReg64 .x2).toNat (p+BitVec.ofNat 64 i) ∧ _ at h
      rw [src,size] at h
      exact h.1
    · have h := (grantA e he).2.2 p w write i hi
      right
      change Discv5.Copy.ARM64.Within (va.readReg64 .x0) (va.readReg64 .x2).toNat (p+BitVec.ofNat 64 i) ∧ _ at h
      rw [dst,size] at h
      exact h.1
end Discv5.SessionPut.ARM64
