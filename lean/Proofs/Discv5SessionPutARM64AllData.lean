import Proofs.Discv5SessionPutARM64DataHelpers
import Proofs.Discv5SessionPutARM64ScanRegions
import Proofs.Discv5SessionPutARM64TailRegions
import Proofs.Discv5SessionPutARM64CopyRegions
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 16384

def EntryDataRegion (base : Address) (s : State) (p : Address) : Prop :=
  Discv5.Copy.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 p ∨
  Discv5.SessionFind.ARM64.ReadRegion (findEntryProxy base s) p ∨
  (Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains p ∨
  FirstCopyDataRegion s p ∨ SecondCopyDataRegion s p ∨
  ScanEntryDataRegion s p ∨ EntryTailDataRegion s p

theorem entry_trace_data_regions {base stop : Address} {a b za zb : State} {trace : List Access}
    (loans : EntryEventLoans base stop a b trace za zb) :
    ∀ e ∈ trace, ∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) →
      ∀ i < w, EntryDataRegion base a (p+BitVec.ofNat 64 i) := by
  obtain ⟨ta,tb,wa,wb,head,mid,tail,eq,ra,rb,ma,mb,pcta,pctb,dst2,src2,size2,ea,eb,prior,copies,tailEq,tailEqB,readyA,readyB,_,_,_,_,k21,k22,k23,k28,spw⟩ := loans
  obtain ⟨va,vb,ua,ub,head1,mid1,tail1,eq1,rva,rvb,pcva,pcvb,dst1,src1,size1,mva,mvb,eua,eub,_,find,first,setup1⟩ := prior
  obtain ⟨fa,fb,head0,tail0,eq0,rfa,rfb,headEq,pcfa,pcfb,sp,a0,a1,a2,table,checked,ctx,_,_,find,truth⟩ := find
  obtain ⟨sa,sb,xa,part,scan,setup,et,ep,_,_,doneA,doneB,grants,selectA,selectB,selectRead,_,setupEq⟩ := find
  obtain ⟨ca,cb,caeq,cbeq,grantA,grantB,_,_,_,_⟩ := first
  obtain ⟨da,db,daeq,dbeq,grantC,grantD,_,_,_,_⟩ := copies
  have regionEq := find_entry_region_eq (base := base) sp a0 a1 a2 table
  have stable := find_preserves_scan_loans checked doneA ctx
  have scratch : sa.readReg64 (.gpr 28)+8#64 = a.readReg64 .x0+8#64 := by
    rw [stable.1,ctx]
    change fa.readReg64 .x0+8#64 = a.readReg64 .x0+8#64
    rw [a0]
  have tableEq : sa.mem.read64 (sa.readReg64 (.gpr 28)+8#64)+0x30db0#64 = Discv5.SessionFind.ARM64.table a := by
    rw [stable.2.2.1]
    exact table
  intro e he p w access i hi
  rw [eq,eq1,eq0,headEq,et,ep,setupEq,caeq,setup1,daeq] at he
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  simp only [or_assoc] at he
  rcases he with h | h | rfl | h | h | rfl | rfl | rfl | rfl | h | rfl | rfl | rfl | rfl | h | h
  · have f := prologue_events_frame a base e h
    rcases access with read | write
    · rw [f.1] at read; contradiction
    · exact Or.inl (f.2 p w write i hi)
  · have f := arg_events_loans base 0 8 (by decide) e h
    rcases access with read | write <;> simp_all
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at access
  · have grant := (grants e h).1
    rcases access with read | write
    · right; left; rw [← regionEq.1]; exact (grant.2.2.1 p w read).2 i hi
    · right; right; left; rw [← regionEq.2]; exact (grant.2.2.2 p w write).2 i hi
  · obtain ⟨_,write,read⟩ := selectA e h
    rcases access with r | w'
    · rcases read with none | ctxread | ⟨j,hj,slotread⟩
      · rw [none] at r; contradiction
      · rw [ctxread] at r; cases r
        right; right; right; right; right; left; left
        rw [← scratch]; exact ⟨i,hi,rfl⟩
      · rw [slotread] at r; cases r
        right; right; right; right; right; left; right
        refine ⟨j,hj,?_⟩; rw [← tableEq]; exact ⟨i,hi,rfl⟩
    · rw [write] at w'; contradiction
  · simp at access
  · simp at access
  · simp at access
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at access
  · right; right; right; left
    exact copy_entry_loan_region dst1 src1 size1 (grantA e h) p w access i hi
  · simp at access
  · simp at access
  · simp at access
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at access
  · right; right; right; right; left
    exact copy_entry_loan_region dst2 src2 size2 (grantC e h) p w access i hi
  · right; right; right; right; right; right
    have z := tail_event_regions base wa e (tailEq ▸ h) p w access i hi
    unfold TailDataRegion at z
    rw [k21,k22,k23,k28,spw] at z
    exact z
end Discv5.SessionPut.ARM64
