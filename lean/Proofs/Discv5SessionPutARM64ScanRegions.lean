import Proofs.Discv5SessionPutARM64PolicyEvents
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def ScanEntryDataRegion (s : State) (p : Address) : Prop :=
  Discv5.Copy.ARM64.Within (s.readReg64 .x0+8#64) 8 p ∨
  ∃ j < 256, Discv5.Copy.ARM64.Within (scanSlot (Discv5.SessionFind.ARM64.table s) j+64#64) 8 p

theorem actual_scan_regions {base stop : Address} {a b za zb : State} {trace : List Access}
    (loans : EntryEventLoans base stop a b trace za zb) :
    ∃ pre mid post : List Access, trace = pre ++ mid ++ post ∧
      ∀ e ∈ mid, e.write = none ∧ ∀ p w, e.read = some (p,w) →
        ∀ i < w, ScanEntryDataRegion a (p+BitVec.ofNat 64 i) := by
  obtain ⟨ta,tb,wa,wb,head,mid,tail,eq,ra,rb,ma,mb,pcta,pctb,_,_,_,ea,eb,prior,rest⟩ := loans
  obtain ⟨qa,qb,ca,cb,head1,mid1,tail1,eq1,rqa,rqb,pcqa,pcqb,_,_,_,mqa,mqb,eqa,eqb,_,find,more⟩ := prior
  obtain ⟨va,vb,head0,tail0,eq0,rva,rvb,headEq,pca,pcb,sp,a0,a1,a2,table,checked,ctx,_,_,find,truth⟩ := find
  obtain ⟨ua,ub,xa,part,scan,setup,et,ep,_,_,doneA,doneB,grants,selectA,selectB,selectRead,_,setupEq⟩ := find
  refine ⟨head0 ++ [observe va (.bl (-236))] ++ xa,scan,setup ++ mid1 ++ tail1 ++ mid ++ tail,?_,?_⟩
  · simp only [eq,eq1,eq0,et,ep,List.append_assoc]
  · have stable := find_preserves_scan_loans checked doneA ctx
    have scratch : ua.readReg64 (.gpr 28)+8#64 = a.readReg64 .x0+8#64 := by
      rw [stable.1,ctx]
      change va.readReg64 .x0+8#64 = a.readReg64 .x0+8#64
      rw [a0]
    have tableEq : ua.mem.read64 (ua.readReg64 (.gpr 28)+8#64)+0x30db0#64 = Discv5.SessionFind.ARM64.table a := by
      rw [stable.2.2.1]
      exact table
    intro e he
    obtain ⟨_,write,read⟩ := selectA e he
    refine ⟨write,?_⟩
    intro p w h i hi
    rcases read with none | ctxread | ⟨j,hj,slotread⟩
    · rw [none] at h; contradiction
    · rw [ctxread] at h
      cases h
      left; rw [← scratch]; exact ⟨i,hi,rfl⟩
    · rw [slotread] at h
      cases h
      right; refine ⟨j,hj,?_⟩
      rw [← tableEq]
      exact ⟨i,hi,rfl⟩
end Discv5.SessionPut.ARM64
