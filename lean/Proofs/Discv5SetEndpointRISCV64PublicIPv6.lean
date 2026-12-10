import Proofs.Discv5SetEndpointRISCV64PublicIPv4
import Proofs.Discv5SetEndpointRISCV64CountedIPv6

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def ipv6ArgumentsPublicTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  familyPublicTrace p s base ++ [.caller (observation s base 32),.caller (observation s base 33)] ++ [.caller (observation s base 34),.caller (observation s base 35),
    .caller (observation s base 36),.caller (observation s base 37),
    .caller (observation s base 38),.caller (observation s base 39)]

theorem ipv6_arguments_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ t, Replay p base (link s) s (ipv6ArgumentsPublicTrace p s base) t ∧ Cursor p s base 40 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧
      t.regs.get? .x11 = some (base - 3060#64) ∧ t.regs.get? .x12 = some 3 ∧
      t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧ t.regs.get? .x14 = some 16 ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨u,start,c,r9,r18,r22,r5,present,memory⟩ := family_dispatch_public entry
  have not4 : family p s ≠ 4#64 := by rw [family6]; decide
  have c32 : Cursor p s base 32 u := by simpa [not4] using c
  obtain ⟨init,c33⟩ := c32.addAt (j := (33 : SiteIndex)) entry .x17 .zero 0 6 rfl rfl rfl
  obtain ⟨branch,c20⟩ := c33.notEqualAt (j := (34 : SiteIndex)) entry .x5 .x17 (family p s) 6 false 88
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [family6]) rfl
  obtain ⟨a,c21⟩ := c20.moveAt (j := (35 : SiteIndex)) entry .x10 .x9 (stateAddress s)
    (by simpa [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r9) rfl rfl
  obtain ⟨b,c22⟩ := c21.auipcAt (j := (36 : SiteIndex)) entry .x11 (-1) rfl rfl
  obtain ⟨d,c23⟩ := c22.addAt (j := (37 : SiteIndex)) entry .x11 .x11
    (sitePC base 35 + ((-1#20) ++ 0#12).signExtend 64) 946
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨e,c24⟩ := c23.addAt (j := (38 : SiteIndex)) entry .x12 .zero 0 3 rfl rfl rfl
  obtain ⟨f,c25⟩ := c24.addAt (j := (39 : SiteIndex)) entry .x13 .x18 (endpointAddress s) 16
    (by simpa [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r18) rfl rfl
  obtain ⟨g,c26⟩ := c25.addAt (j := (40 : SiteIndex)) entry .x14 .zero 0 16 rfl rfl rfl
  have observed (i : SiteIndex) (clean : dataSite i = false) (z : Machine) :
      observation z base i = observation s base i := register_observation_public i clean
  have run := (((((((start.append init).append branch).append a).append b).append d).append e).append f).append g
  simp only [observed 32 rfl,observed 33 rfl,observed 34 rfl,observed 35 rfl,observed 36 rfl,observed 37 rfl,
    observed 38 rfl,observed 39 rfl] at run
  refine ⟨_,?_,c26,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [ipv6ArgumentsPublicTrace,List.append_assoc,List.singleton_append] using run
  · exact (((((((present.writeAdvance _ _ _ _ _).jumpTo _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22,memory]
  change base + 90#64 + (-4096#64) + 946#64 = base - 3060#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl
  exact memory


def ipv6EntryPublicTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  ipv6ArgumentsPublicTrace p s base ++ [.caller (observation s base 40)]

theorem ipv6_enters_entry_set_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ t, Replay p base (link s) s (ipv6EntryPublicTrace p s base) t ∧ Frame p s t ∧ SavedPresent t ∧
      t.regs.get? .PC = some (entrySetPC base) ∧ t.regs.get? .x1 = some (resumePC base 106) ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some (base - 3060#64) ∧
      t.regs.get? .x12 = some 3 ∧ t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧
      t.regs.get? .x14 = some 16 ∧ t.regs.get? .x2 = some (localStack s).base ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨u,start,c,present,r9,r18,r22,r10,r11,r12,r13,r14,memory⟩ := ipv6_arguments_public entry family6
  obtain ⟨call,frame,pc,link,_⟩ := enter_entry_set entry c.frame 40 c.pc (-650) rfl rfl rfl (entry_set_halfword entry)
  have obs : observation u base 40 = observation s base 40 := register_observation_public 40 rfl
  have run := start.append call
  rw [obs] at run
  refine ⟨_,?_,frame,?_,pc,link,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [ipv6EntryPublicTrace] using run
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


theorem ipv6_entry_public_trace_equal {p q : Placement} {s t : Machine} {base : Address}
    (stack : stackPointer s = stackPointer t) (endpoint : endpointAddress s = endpointAddress t) :
    ipv6EntryPublicTrace p s base = ipv6EntryPublicTrace q t base := by
  have head := family_public_trace_equal (p := p) (q := q) (base := base) stack endpoint
  have eqObs (i : SiteIndex) (clean : dataSite i = false) :
      observation s base i = observation t base i := register_observation_public i clean
  simp only [ipv6EntryPublicTrace,ipv6ArgumentsPublicTrace,head,eqObs 32 rfl,eqObs 33 rfl,eqObs 34 rfl,eqObs 35 rfl,
    eqObs 36 rfl,eqObs 37 rfl,eqObs 38 rfl,eqObs 39 rfl,eqObs 40 rfl]

theorem ipv6_after_first_call_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u t child, Replay p base (link s) s (ipv6EntryPublicTrace p s base ++ child.map Event.entrySet) t ∧
      u.regs.get? .x2 = some (localStack s).base ∧ u.regs.get? .x1 = some (resumePC base 106) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t child ∧
      Discv5.EntrySet.RISCV64.Result p u t ∧ Cursor p s base 41 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ child.length ≤ 14504 := by
  obtain ⟨u,path,frame,present,pc,ret,r9,r18,r22,state,key,keySize,value,valueSize,sp,memory⟩ :=
    ipv6_enters_entry_set_public entry family6
  have ready := child_ipv6_entry entry frame present pc ret sp state key keySize value valueSize memory
  obtain ⟨t,child,childPath,done,result,returned,stack,saved,bound⟩ :=
    ipv6_first_child entry frame present pc ret sp state key keySize value valueSize memory
  have frame' := ipv4_child_return_frame frame sp state ready done
  have pc' : t.regs.get? .PC = some (sitePC base 41) := by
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
  exact ⟨u,t,child,path.append childPath,sp,ret,frame,⟨child_ipv6_key key keySize,child_ipv6_value value valueSize⟩,memory,state,ready,done,result,⟨frame',pc',stack'⟩,present',r9',r18',r22',bound⟩


/-- The IPv6 caller and the entire actual first EntrySet call have identical
observations when the endpoint's public inputs agree. -/
theorem ipv6_first_call_public_pair {p q : Placement} {s t : Machine} {base : Address}
    (left : Entry p s base) (right : Entry q t base) (same : SamePublic p q s t)
    (family6 : family p s = 6#64) :
    ∃ u v a b trace, Replay p base (link s) s trace a ∧ Replay q base (link t) t trace b ∧
      Cursor p s base 41 a ∧ Cursor q t base 41 b ∧
      Discv5.EntrySet.RISCV64.SamePublic p q u v ∧
      Discv5.EntrySet.RISCV64.Result p u a ∧ Discv5.EntrySet.RISCV64.Result q v b ∧
      a.regs.get? .x22 = some 0 ∧ b.regs.get? .x22 = some 0 := by
  have familyOther : family q t = 6#64 := same.family.symm.trans family6
  obtain ⟨u,a,traceA,pathA,spA,retA,frameA,loansA,memA,stateA,readyA,doneA,resultA,
    cursorA,presentA,r9A,r18A,r22A,boundA⟩ := ipv6_after_first_call_public left family6
  obtain ⟨v,b,traceB,pathB,spB,retB,frameB,loansB,memB,stateB,readyB,doneB,resultB,
    cursorB,presentB,r9B,r18B,r22B,boundB⟩ := ipv6_after_first_call_public right familyOther
  have localEq : (localStack s).base = (localStack t).base := by simp [localStack,same.stack]
  have stackEq : Discv5.EntrySet.RISCV64.stackPointer u = Discv5.EntrySet.RISCV64.stackPointer v := by
    simp [Discv5.EntrySet.RISCV64.stackPointer,spA,spB,localEq]
  have linkEq : link u = link v := by simp [link,retA,retB]
  have pub := first_child_public true left right frameA frameB loansA loansB memA memB
    stateA stateB same.state same.endpoint stackEq linkEq same.keys
  have traces := first_child_public_trace true left right frameA frameB loansA loansB memA memB
    stateA stateB same.state same.endpoint stackEq linkEq same.keys readyA readyB doneA doneB
  have heads := ipv6_entry_public_trace_equal (p := p) (q := q) (base := base) same.stack same.endpoint
  refine ⟨u,v,a,b,_,pathA,?_,cursorA,cursorB,pub,resultA,resultB,r22A,r22B⟩
  rw [heads,traces]
  exact pathB

def ipv6PortSetupTail (s : Machine) (base : Address) : List Event :=
  [.caller (observation s base 41),.caller (observation s base 42),.caller (observation s base 43),
   .caller (observation s base 44)]

theorem ipv6_port_setup_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u v child t, Replay p base (link s) s (ipv6EntryPublicTrace p s base ++ child.map Event.entrySet ++ ipv6PortSetupTail s base) t ∧
      u.regs.get? .x2 = some (localStack s).base ∧ u.regs.get? .x1 = some (resumePC base 106) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u v child ∧ Cursor p s base 45 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,child,path,sp,ret,firstFrame,firstLoans,firstMemory,firstState,ready,done,result,c,present,r9,r18,r22,bound⟩ := ipv6_after_first_call_public entry family6
  have r10 : v.regs.get? .x10 = some (firstCode p u) := result.1
  obtain ⟨a,c28⟩ := c.orAt (j := (42 : SiteIndex)) entry .x22 .x22 .x10 0 (firstCode p u)
    (by simpa [prepared,Gpr.read,read_put_other] using r22)
    (by simpa [prepared,Gpr.read,read_put_other] using r10) rfl rfl
  obtain ⟨b,c29⟩ := c28.auipcAt (j := (43 : SiteIndex)) entry .x19 (-1) rfl rfl
  obtain ⟨d,c30⟩ := c29.addAt (j := (44 : SiteIndex)) entry .x19 .x19
    (sitePC base 42 + ((-1#20) ++ 0#12).signExtend 64) 926
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨e,c31⟩ := c30.addAt (j := (45 : SiteIndex)) entry .x20 .zero 0 4 rfl rfl rfl
  have observed (i : SiteIndex) (clean : dataSite i = false) (z : Machine) :
      observation z base i = observation s base i := register_observation_public i clean
  have run := (((path.append a).append b).append d).append e
  simp only [observed 41 rfl,observed 42 rfl,observed 43 rfl,observed 44 rfl] at run
  refine ⟨u,v,child,_,?_,sp,ret,done,c31,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,?_,?_⟩
  · simpa only [ipv6PortSetupTail,List.append_assoc,List.singleton_append] using run
  · rfl
  · exact (((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22]
  · change base + 114#64 + (-4096#64) + 926#64 = base - 3056#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · exact result
  · have childAbi := _root_.RISCV64.discv5_entry_set.equal.abi p u (entrySetPC base) v child ready done
    have firstSp := childAbi.2.1.symm.trans c.stack
    exact child_spill_preserved entry firstSp firstState ready done (spill_initial firstMemory)


theorem ipv6_load_port_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u v child t, Replay p base (link s) s (ipv6EntryPublicTrace p s base ++ child.map Event.entrySet ++ ipv6PortSetupTail s base ++ [.caller (observation (put s .x18 (endpointAddress s)) base 45)]) t ∧
      u.regs.get? .x2 = some (localStack s).base ∧ u.regs.get? .x1 = some (resumePC base 106) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u v child ∧ Cursor p s base 46 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,child,t,path,sp,ret,done,c,memory,present,r9,r18,r22,r19,r20,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_port_setup_public entry family6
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


theorem ipv6_port_dispatch_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u v child t, Replay p base (link s) s
      (ipv6EntryPublicTrace p s base ++ child.map Event.entrySet ++ ipv6PortSetupTail s base ++
        [.caller (observation (put s .x18 (endpointAddress s)) base 45),.caller (observation s base 46)]) t ∧
      u.regs.get? .x2 = some (localStack s).base ∧ u.regs.get? .x1 = some (resumePC base 106) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u v child ∧
      (if port p s = 0#64 then Cursor p s base 62 t else Cursor p s base 47 t) ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,child,t,path,sp,ret,done,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_load_port_public entry family6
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
