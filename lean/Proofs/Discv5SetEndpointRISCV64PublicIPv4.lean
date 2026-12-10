import Proofs.Discv5SetEndpointRISCV64PublicFamily

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def ipv4ArgumentsPublicTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  familyPublicTrace p s base ++ [.caller (observation s base 20),.caller (observation s base 21),
    .caller (observation s base 22),.caller (observation s base 23),
    .caller (observation s base 24),.caller (observation s base 25)]

theorem ipv4_arguments_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ t, Replay p base (link s) s (ipv4ArgumentsPublicTrace p s base) t ∧ Cursor p s base 26 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧
      t.regs.get? .x11 = some (base - 3068#64) ∧ t.regs.get? .x12 = some 2 ∧
      t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧ t.regs.get? .x14 = some 4 ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨u,start,c,r9,r18,r22,_,present,memory⟩ := family_dispatch_public entry
  have c20 : Cursor p s base 20 u := by simpa [family4] using c
  obtain ⟨a,c21⟩ := c20.moveAt (j := (21 : SiteIndex)) entry .x10 .x9 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using r9) rfl rfl
  obtain ⟨b,c22⟩ := c21.auipcAt (j := (22 : SiteIndex)) entry .x11 (-1) rfl rfl
  obtain ⟨d,c23⟩ := c22.addAt (j := (23 : SiteIndex)) entry .x11 .x11
    (sitePC base 21 + ((-1#20) ++ 0#12).signExtend 64) 982
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨e,c24⟩ := c23.addAt (j := (24 : SiteIndex)) entry .x12 .zero 0 2 rfl rfl rfl
  obtain ⟨f,c25⟩ := c24.addAt (j := (25 : SiteIndex)) entry .x13 .x18 (endpointAddress s) 16
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r18) rfl rfl
  obtain ⟨g,c26⟩ := c25.addAt (j := (26 : SiteIndex)) entry .x14 .zero 0 4 rfl rfl rfl
  have observed (i : SiteIndex) (clean : dataSite i = false) (z : Machine) :
      observation z base i = observation s base i := register_observation_public i clean
  have run := (((((start.append a).append b).append d).append e).append f).append g
  simp only [observed 20 rfl,observed 21 rfl,observed 22 rfl,observed 23 rfl,
    observed 24 rfl,observed 25 rfl] at run
  refine ⟨_,?_,c26,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [ipv4ArgumentsPublicTrace,List.append_assoc,List.singleton_append] using run
  · exact (((((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22,memory]
  change base + 46#64 + (-4096#64) + 982#64 = base - 3068#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl
  exact memory


def ipv4EntryPublicTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  ipv4ArgumentsPublicTrace p s base ++ [.caller (observation s base 26)]

theorem ipv4_enters_entry_set_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ t, Replay p base (link s) s (ipv4EntryPublicTrace p s base) t ∧ Frame p s t ∧ SavedPresent t ∧
      t.regs.get? .PC = some (entrySetPC base) ∧ t.regs.get? .x1 = some (resumePC base 62) ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some (base - 3068#64) ∧
      t.regs.get? .x12 = some 2 ∧ t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧
      t.regs.get? .x14 = some 4 ∧ t.regs.get? .x2 = some (localStack s).base ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨u,start,c,present,r9,r18,r22,r10,r11,r12,r13,r14,memory⟩ := ipv4_arguments_public entry family4
  obtain ⟨call,frame,pc,link,_⟩ := enter_entry_set entry c.frame 26 c.pc (-606) rfl rfl rfl (entry_set_halfword entry)
  have obs : observation u base 26 = observation s base 26 := register_observation_public 26 rfl
  have run := start.append call
  rw [obs] at run
  refine ⟨_,?_,frame,?_,pc,link,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [ipv4EntryPublicTrace] using run
  · exact ((present.put .nextPC _).put .x1 _).put .PC _
  · simpa [enterEntrySet,read_put_other] using r9
  · simpa [enterEntrySet,read_put_other] using r18
  · simpa [enterEntrySet,read_put_other] using r22
  · simpa [enterEntrySet,read_put_other] using r10
  · simpa [enterEntrySet,read_put_other] using r11
  · simpa [enterEntrySet,read_put_other] using r12
  · simpa [enterEntrySet,read_put_other] using r13
  · simpa [enterEntrySet,read_put_other] using r14
  · simpa [enterEntrySet,read_put_other] using c.stack
  · simpa [enterEntrySet] using memory


theorem ipv4_entry_public_trace_equal {p q : Placement} {s t : Machine} {base : Address}
    (stack : stackPointer s = stackPointer t) (endpoint : endpointAddress s = endpointAddress t) :
    ipv4EntryPublicTrace p s base = ipv4EntryPublicTrace q t base := by
  have head := family_public_trace_equal (p := p) (q := q) (base := base) stack endpoint
  have eqObs (i : SiteIndex) (clean : dataSite i = false) :
      observation s base i = observation t base i := register_observation_public i clean
  simp only [ipv4EntryPublicTrace,ipv4ArgumentsPublicTrace,head,eqObs 20 rfl,eqObs 21 rfl,
    eqObs 22 rfl,eqObs 23 rfl,eqObs 24 rfl,eqObs 25 rfl,eqObs 26 rfl]

theorem ipv4_after_first_call_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ u t child, Replay p base (link s) s (ipv4EntryPublicTrace p s base ++ child.map Event.entrySet) t ∧
      u.regs.get? .x2 = some (localStack s).base ∧ u.regs.get? .x1 = some (resumePC base 62) ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t child ∧
      Discv5.EntrySet.RISCV64.Result p u t ∧ Cursor p s base 27 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ child.length ≤ 14504 := by
  obtain ⟨u,path,frame,present,pc,ret,r9,r18,r22,state,key,keySize,value,valueSize,sp,memory⟩ :=
    ipv4_enters_entry_set_public entry family4
  have ready := child_ipv4_entry entry frame present pc ret sp state key keySize value valueSize memory
  obtain ⟨t,child,childPath,done,result,returned,stack,saved,bound⟩ :=
    ipv4_first_child entry frame present pc ret sp state key keySize value valueSize memory
  have frame' := ipv4_child_return_frame frame sp state ready done
  have pc' : t.regs.get? .PC = some (sitePC base 27) := by
    simpa [resumePC,sitePC,siteAt,sites] using returned
  have stack' : t.regs.get? .x2 = some (localStack s).base := stack.trans sp
  have r9' : t.regs.get? .x9 = some (stateAddress s) := by
    have h := saved 2 (by decide)
    simpa [Discv5.Bucket.RISCV64.savedGpr,r9] using h
  have r18' : t.regs.get? .x18 = some (endpointAddress s) := by
    have h := saved 3 (by decide)
    simpa [Discv5.Bucket.RISCV64.savedGpr,r18] using h
  have r22' : t.regs.get? .x22 = some 0 := by
    have h := saved 7 (by decide)
    simpa [Discv5.Bucket.RISCV64.savedGpr,r22] using h
  have present' : SavedPresent t := by
    intro i fit
    obtain ⟨value,known⟩ := present i fit
    exact ⟨value,(saved i fit).trans known⟩
  exact ⟨u,t,child,path.append childPath,sp,ret,frame,⟨child_ipv4_key key keySize,child_ipv4_value value valueSize⟩,memory,state,ready,done,result,⟨frame',pc',stack'⟩,present',r9',r18',r22',bound⟩


/-- The IPv4 caller and the entire actual first EntrySet call have identical
observations when the endpoint's public inputs agree. -/
theorem ipv4_first_call_public_pair {p q : Placement} {s t : Machine} {base : Address}
    (left : Entry p s base) (right : Entry q t base) (same : SamePublic p q s t)
    (family4 : family p s = 4#64) :
    ∃ u v a b trace, Replay p base (link s) s trace a ∧ Replay q base (link t) t trace b ∧
      Cursor p s base 27 a ∧ Cursor q t base 27 b ∧
      Discv5.EntrySet.RISCV64.SamePublic p q u v ∧
      Discv5.EntrySet.RISCV64.Result p u a ∧ Discv5.EntrySet.RISCV64.Result q v b ∧
      a.regs.get? .x22 = some 0 ∧ b.regs.get? .x22 = some 0 := by
  have familyOther : family q t = 4#64 := same.family.symm.trans family4
  obtain ⟨u,a,traceA,pathA,spA,retA,frameA,loansA,memA,stateA,readyA,doneA,resultA,
    cursorA,presentA,r9A,r18A,r22A,boundA⟩ := ipv4_after_first_call_public left family4
  obtain ⟨v,b,traceB,pathB,spB,retB,frameB,loansB,memB,stateB,readyB,doneB,resultB,
    cursorB,presentB,r9B,r18B,r22B,boundB⟩ := ipv4_after_first_call_public right familyOther
  have localEq : (localStack s).base = (localStack t).base := by simp [localStack,same.stack]
  have stackEq : Discv5.EntrySet.RISCV64.stackPointer u = Discv5.EntrySet.RISCV64.stackPointer v := by
    simp [Discv5.EntrySet.RISCV64.stackPointer,spA,spB,localEq]
  have linkEq : link u = link v := by simp [link,retA,retB]
  have pub := first_child_public false left right frameA frameB loansA loansB memA memB
    stateA stateB same.state same.endpoint stackEq linkEq same.keys
  have traces := first_child_public_trace false left right frameA frameB loansA loansB memA memB
    stateA stateB same.state same.endpoint stackEq linkEq same.keys readyA readyB doneA doneB
  have heads := ipv4_entry_public_trace_equal (p := p) (q := q) (base := base) same.stack same.endpoint
  refine ⟨u,v,a,b,_,pathA,?_,cursorA,cursorB,pub,resultA,resultB,r22A,r22B⟩
  rw [heads,traces]
  exact pathB

def ipv4PortSetupTail (s : Machine) (base : Address) : List Event :=
  [.caller (observation s base 27),.caller (observation s base 28),.caller (observation s base 29),
   .caller (observation s base 30),.caller (observation s base 31)]

theorem ipv4_port_setup_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ u v child t, Replay p base (link s) s (ipv4EntryPublicTrace p s base ++ child.map Event.entrySet ++ ipv4PortSetupTail s base) t ∧
      u.regs.get? .x2 = some (localStack s).base ∧ u.regs.get? .x1 = some (resumePC base 62) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u v child ∧ Cursor p s base 45 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3064#64) ∧
      t.regs.get? .x20 = some 3 ∧ Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,child,path,sp,ret,firstFrame,firstLoans,firstMemory,firstState,ready,done,result,c,present,r9,r18,r22,bound⟩ := ipv4_after_first_call_public entry family4
  have r10 : v.regs.get? .x10 = some (firstCode p u) := result.1
  obtain ⟨a,c28⟩ := c.orAt (j := (28 : SiteIndex)) entry .x22 .x22 .x10 0 (firstCode p u)
    (by simpa [prepared,Gpr.read,read_put_other] using r22)
    (by simpa [prepared,Gpr.read,read_put_other] using r10) rfl rfl
  obtain ⟨b,c29⟩ := c28.auipcAt (j := (29 : SiteIndex)) entry .x19 (-1) rfl rfl
  obtain ⟨d,c30⟩ := c29.addAt (j := (30 : SiteIndex)) entry .x19 .x19
    (sitePC base 28 + ((-1#20) ++ 0#12).signExtend 64) 962
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨e,c31⟩ := c30.addAt (j := (31 : SiteIndex)) entry .x20 .zero 0 3 rfl rfl rfl
  obtain ⟨f,c45⟩ := c31.jumpAt (j := (45 : SiteIndex)) entry 44 rfl rfl
  have observed (i : SiteIndex) (clean : dataSite i = false) (z : Machine) :
      observation z base i = observation s base i := register_observation_public i clean
  have run := ((((path.append a).append b).append d).append e).append f
  simp only [observed 27 rfl,observed 28 rfl,observed 29 rfl,observed 30 rfl,observed 31 rfl] at run
  refine ⟨u,v,child,_,?_,sp,ret,done,c45,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,?_,?_⟩
  · simpa only [ipv4PortSetupTail,List.append_assoc,List.singleton_append] using run
  · rfl
  · exact ((((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).jumpTo _
  all_goals try simp [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22]
  · change base + 70#64 + (-4096#64) + 962#64 = base - 3064#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · exact result
  · have childAbi := _root_.RISCV64.discv5_entry_set.equal.abi p u (entrySetPC base) v child ready done
    have firstSp := childAbi.2.1.symm.trans c.stack
    exact child_spill_preserved entry firstSp firstState ready done (spill_initial firstMemory)


theorem ipv4_load_port_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ u v child t, Replay p base (link s) s (ipv4EntryPublicTrace p s base ++ child.map Event.entrySet ++ ipv4PortSetupTail s base ++ [.caller (observation (put s .x18 (endpointAddress s)) base 45)]) t ∧
      u.regs.get? .x2 = some (localStack s).base ∧ u.regs.get? .x1 = some (resumePC base 62) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u v child ∧ Cursor p s base 46 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3064#64) ∧
      t.regs.get? .x20 = some 3 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,child,t,path,sp,ret,done,c,memory,present,r9,r18,r22,r19,r20,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv4_port_setup_public entry family4
  have reads : ∀ k < 8, Readable s base (endpointAddress s + (0#12).signExtend 64 + BitVec.ofNat 64 k) := by
    intro k hk
    apply endpoint_readable
    simpa using endpoint_span entry 0 8 (by decide) k hk
  have aligned : (endpointAddress s + (0#12).signExtend 64).toNat % 8 = 0 := by
    simpa using entry.endpointAligned
  obtain ⟨load,cl⟩ := c.loadAt (j := (46 : SiteIndex)) entry .x18 .x5 (endpointAddress s) 0
    (by simpa [prepared,Gpr.read,read_put_other] using r18) reads aligned rfl rfl
  have same := endpoint_word_preserved entry c.frame 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at same
  have obs : observation t base 45 = observation (put s .x18 (endpointAddress s)) base 45 := by
    apply port_observation_public
    exact r18.trans (read_put s .x18 (endpointAddress s)).symm
  have run := path.append load
  rw [obs] at run
  refine ⟨u,v,child,_,?_,sp,ret,done,cl,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · simpa only [List.append_assoc] using run
  · exact memory
  · exact present.writeAdvance _ _ _ _ _
  all_goals simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,port, same,memory,r9,r18,r22,r19,r20]


theorem ipv4_port_dispatch_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ u v child t, Replay p base (link s) s
      (ipv4EntryPublicTrace p s base ++ child.map Event.entrySet ++ ipv4PortSetupTail s base ++
        [.caller (observation (put s .x18 (endpointAddress s)) base 45),.caller (observation s base 46)]) t ∧
      u.regs.get? .x2 = some (localStack s).base ∧ u.regs.get? .x1 = some (resumePC base 62) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u v child ∧
      (if port p s = 0#64 then Cursor p s base 62 t else Cursor p s base 47 t) ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3064#64) ∧
      t.regs.get? .x20 = some 3 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,child,t,path,sp,ret,done,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv4_load_port_public entry family4
  by_cases zero : port p s = 0#64
  · obtain ⟨branch,next⟩ := c.equalAt (j := (62 : SiteIndex)) entry .x5 .zero (port p s) 0 true 44
      (by simpa [prepared,Gpr.read,read_put_other] using r5) rfl rfl (by simp [zero]) rfl
    have obs : observation t base 46 = observation s base 46 := register_observation_public 46 rfl
    have run := path.append branch
    rw [obs] at run
    refine ⟨u,v,child,jumpTo t (sitePC base 62),?_,sp,ret,done,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simpa only [List.append_assoc,List.singleton_append] using run
    · simpa [zero] using next
    · exact memory
    · exact present.jumpTo _
    all_goals simp [jumpTo,read_put_other,memory,r9,r18,r22,r19,r20,r5]
  · obtain ⟨branch,next⟩ := c.equalAt (j := (47 : SiteIndex)) entry .x5 .zero (port p s) 0 false 44
      (by simpa [prepared,Gpr.read,read_put_other] using r5) rfl rfl (by simp [zero]) rfl
    have obs : observation t base 46 = observation s base 46 := register_observation_public 46 rfl
    have run := path.append branch
    rw [obs] at run
    refine ⟨u,v,child,jumpTo t (sitePC base 47),?_,sp,ret,done,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simpa only [List.append_assoc,List.singleton_append] using run
    · simpa [zero] using next
    · exact memory
    · exact present.jumpTo _
    all_goals simp [jumpTo,read_put_other,memory,r9,r18,r22,r19,r20,r5]


end Discv5.SetEndpoint.RISCV64
