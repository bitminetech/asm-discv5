import Proofs.Discv5SessionPutARM64PolicyEvents
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 16384

theorem entry_event_ordinal_bound {base stop : Address} {a b za zb : State} {trace : List Access}
    (loans : EntryEventLoans base stop a b trace za zb) : trace.length ≤ 123269 := by
  obtain ⟨ta,tb,wa,wb,head,mid,tail,eq,ra,rb,ma,mb,pcta,pctb,tx0,tx1,tx2,ea,eb,prior,copies,tailEq,tailEqB,readyA,readyB,_,_,_,_⟩ := loans
  obtain ⟨va,vb,ua,ub,head1,mid1,tail1,eq1,rva,rvb,pcva,pcvb,vx0,vx1,vx2,mva,mvb,eua,eub,_,find,first,setup1⟩ := prior
  obtain ⟨fa,fb,head0,tail0,eq0,rfa,rfb,headEq,pcfa,pcfb,_,_,_,_,_,entry,_,_,_,find,_⟩ := find
  obtain ⟨sa,sb,xa,part,scan,setup,et,ep,_,_,doneA,doneB,grants,selectA,selectB,selectRead,scanLen,setupEq⟩ := find
  obtain ⟨ca,cb,caeq,cbeq,grantA,grantB,firstEntry,firstDone,_,_⟩ := first
  obtain ⟨da,db,daeq,dbeq,grantC,grantD,secondEntry,secondDone,_,_⟩ := copies
  obtain ⟨_,_,_,_,_,_,findBound⟩ := ARM64.discv5_session_find.equal.termination (linkedFind fa) entry
  have fLen : xa.length ≤ 121113 := findBound sa xa doneA.1
  obtain ⟨u,ct,_,_,len,_,unique,_⟩ := ARM64.discv5_copy.equal.termination _ firstEntry
  obtain ⟨_,same⟩ := unique ua ca firstDone
  have firstSize : Discv5.Copy.ARM64.size ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7112#64))) = 32 := by
    simpa [Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat vx2
  have cLen : ca.length = 28 := by rw [same,len,firstSize]
  obtain ⟨v,dt,_,_,len2,_,unique2,_⟩ := ARM64.discv5_copy.equal.termination _ secondEntry
  obtain ⟨_,same2⟩ := unique2 wa da secondDone
  have secondSize : Discv5.Copy.ARM64.size ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) = 32 := by
    simpa [Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat tx2
  have dLen : da.length = 28 := by rw [same2,len2,secondSize]
  rw [eq,eq1,eq0,headEq,et,ep,setupEq,caeq,setup1,daeq,tailEq]
  simp [prologueEvents,saveEvents,argEvents,writeEvents,restoreEvents,List.length_append,cLen,dLen]
  omega

theorem entry_policy_ordinal_bound {base stop : Address} {s : State} (h : EntryPolicy base stop s) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = stop ∧ trace.length ≤ 123269 ∧
      ∀ u xs, Replay base stop s xs u → xs.length ≤ 123269 := by
  have pub : EntryPublicEq base s s := by
    constructor
    · constructor <;> intros <;> rfl
    all_goals rfl
  obtain ⟨trace,t,_,run,_,loans,atStop,_⟩ := entry_policy_event_execution h h pub
  have len := entry_event_ordinal_bound loans
  refine ⟨trace,t,run,atStop,len,?_⟩
  intro u xs prior
  exact Nat.le_trans (replay_bounded_by_stop prior run atStop) len
end Discv5.SessionPut.ARM64
