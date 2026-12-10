import Proofs.Discv5SetEndpointRISCV64CountedIPv4
import Proofs.Discv5SetEndpointRISCV64IPv6Port

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem ipv6_arguments_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ trace t, Replay p base (link s) s trace t ∧ trace.length = 28 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Cursor p s base 40 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧
      t.regs.get? .x11 = some (base - 3060#64) ∧ t.regs.get? .x12 = some 3 ∧
      t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧ t.regs.get? .x14 = some 16 ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,count,grants,c,r9,r18,r22,r5,present,memory⟩ := family_dispatch_count entry
  have not4 : family p s ≠ 4#64 := by rw [family6]; decide
  have c32 : Cursor p s base 32 u := by simpa [not4] using c
  obtain ⟨init,c33⟩ := c32.addAt (j := (33 : SiteIndex)) entry .x17 .zero 0 6 rfl rfl rfl
  obtain ⟨branch,c34⟩ := c33.notEqualAt (j := (34 : SiteIndex)) entry .x5 .x17 (family p s) 6 false 88
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [family6]) rfl
  obtain ⟨a,c35⟩ := c34.moveAt (j := (35 : SiteIndex)) entry .x10 .x9 (stateAddress s)
    (by simpa [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r9) rfl rfl
  obtain ⟨b,c36⟩ := c35.auipcAt (j := (36 : SiteIndex)) entry .x11 (-1) rfl rfl
  obtain ⟨d,c37⟩ := c36.addAt (j := (37 : SiteIndex)) entry .x11 .x11
    (sitePC base 35 + ((-1#20) ++ 0#12).signExtend 64) 946
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨e,c38⟩ := c37.addAt (j := (38 : SiteIndex)) entry .x12 .zero 0 3 rfl rfl rfl
  obtain ⟨f,c39⟩ := c38.addAt (j := (39 : SiteIndex)) entry .x13 .x18 (endpointAddress s) 16
    (by simpa [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r18) rfl rfl
  obtain ⟨g,c40⟩ := c39.addAt (j := (40 : SiteIndex)) entry .x14 .zero 0 16 rfl rfl rfl
  refine ⟨_,_,(((((((start.append init).append branch).append a).append b).append d).append e).append f).append g,?_,?_,c40,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [List.length_append,count]
  · intro ev member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with (((((((old | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · exact grants ev old
    · exact caller_granted_register_site entry 32 rfl
    · exact caller_granted_register_site entry 33 rfl
    · exact caller_granted_register_site entry 34 rfl
    · exact caller_granted_register_site entry 35 rfl
    · exact caller_granted_register_site entry 36 rfl
    · exact caller_granted_register_site entry 37 rfl
    · exact caller_granted_register_site entry 38 rfl
    · exact caller_granted_register_site entry 39 rfl
  · exact ((((((((present.writeAdvance _ _ _ _ _).jumpTo _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _)
  all_goals try simp [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22,memory]
  · change base + 90#64 + (-4096#64) + 946#64 = base - 3060#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · exact memory


theorem ipv6_enters_entry_set_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ trace t, Replay p base (link s) s trace t ∧ trace.length = 29 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Frame p s t ∧ SavedPresent t ∧
      t.regs.get? .PC = some (entrySetPC base) ∧ t.regs.get? .x1 = some (resumePC base 106) ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧
      t.regs.get? .x11 = some (base - 3060#64) ∧ t.regs.get? .x12 = some 3 ∧
      t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧ t.regs.get? .x14 = some 16 ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,count,grants,c,present,r9,r18,r22,r10,r11,r12,r13,r14,memory⟩ := ipv6_arguments_count entry family6
  obtain ⟨call,frame,pc,ret,_⟩ := enter_entry_set entry c.frame 40 c.pc (-650) rfl rfl rfl (entry_set_halfword entry)
  refine ⟨_,_,start.append call,?_,?_,frame,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [List.length_append,count]
  · intro ev member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with old | rfl
    · exact grants ev old
    · exact caller_granted_register_site entry 40 rfl
  · exact ((present.put .nextPC _).put .x1 _).put .PC _
  all_goals try simp [enterEntrySet,read_put_other,r9,r18,r22,r10,r11,r12,r13,r14,c.stack]
  exact memory


theorem ipv6_after_first_call_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u t pretrace child, Replay p base (link s) s (pretrace ++ child.map Event.entrySet) t ∧
      pretrace.length = 29 ∧ (∀ e ∈ pretrace ++ child.map Event.entrySet, EventGranted p s base e) ∧ Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t child ∧
      Discv5.EntrySet.RISCV64.Result p u t ∧ Cursor p s base 41 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ child.length ≤ 14504 := by
  obtain ⟨pretrace,u,path,count,grants,frame,present,pc,ret,r9,r18,r22,state,key,keySize,value,valueSize,sp,memory⟩ :=
    ipv6_enters_entry_set_count entry family6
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
  have allGrants : ∀ e ∈ pretrace ++ child.map Event.entrySet, EventGranted p s base e := by
    intro e member
    simp only [List.mem_append,List.mem_map] at member
    rcases member with old | ⟨access,seen,rfl⟩
    · exact grants e old
    · exact ipv6_entry_child_granted entry sp state key keySize value valueSize ready done access seen
  exact ⟨u,t,pretrace,child,path.append childPath,count,allGrants,frame,⟨child_ipv6_key key keySize,child_ipv6_value value valueSize⟩,memory,state,ready,done,result,⟨frame',pc',stack'⟩,present',r9',r18',r22',bound⟩


theorem ipv6_port_setup_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ trace.length ≤ 14537 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Cursor p s base 45 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,pretrace,child,path,count,grants,firstFrame,firstLoans,firstMemory,firstState,ready,done,result,c,present,r9,r18,r22,bound⟩ := ipv6_after_first_call_count entry family6
  have childAbi := _root_.RISCV64.discv5_entry_set.equal.abi p u (entrySetPC base) v child ready done
  have firstSp := childAbi.2.1.symm.trans c.stack
  have spill := child_spill_preserved entry firstSp firstState ready done (spill_initial firstMemory)
  have r10 : v.regs.get? .x10 = some (firstCode p u) := result.1
  obtain ⟨a,c42⟩ := c.orAt (j := (42 : SiteIndex)) entry .x22 .x22 .x10 0 (firstCode p u)
    (by simpa [prepared,Gpr.read,read_put_other] using r22)
    (by simpa [prepared,Gpr.read,read_put_other] using r10) rfl rfl
  obtain ⟨b,c43⟩ := c42.auipcAt (j := (43 : SiteIndex)) entry .x19 (-1) rfl rfl
  obtain ⟨d,c44⟩ := c43.addAt (j := (44 : SiteIndex)) entry .x19 .x19
    (sitePC base 42 + ((-1#20) ++ 0#12).signExtend 64) 926
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨e,c45⟩ := c44.addAt (j := (45 : SiteIndex)) entry .x20 .zero 0 4 rfl rfl rfl
  refine ⟨u,v,_,_,(((path.append a).append b).append d).append e,?_,?_,c45,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · simp only [List.length_append,List.length_map,List.length_singleton,count]; omega
  · intro ev member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with (((old | rfl) | rfl) | rfl) | rfl
    · exact grants ev (List.mem_append.mpr old)
    · exact caller_granted_register_site entry 41 rfl
    · exact caller_granted_register_site entry 42 rfl
    · exact caller_granted_register_site entry 43 rfl
    · exact caller_granted_register_site entry 44 rfl
  · rfl
  · exact (((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22]
  change base + 114#64 + (-4096#64) + 926#64 = base - 3056#64
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
  rfl



theorem ipv6_load_port_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ trace.length ≤ 14538 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Cursor p s base 46 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,count,grants,c,memory,present,r9,r18,r22,r19,r20,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_port_setup_count entry family6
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
  refine ⟨u,v,_,_,path.append load,?_,?_,cl,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · intro ev member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with old | rfl
    · exact grants ev old
    · exact caller_port_load_granted entry r18
  · exact memory
  · exact present.writeAdvance _ _ _ _ _
  all_goals simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,port, same,memory,r9,r18,r22,r19,r20]



theorem ipv6_port_dispatch_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ trace.length ≤ 14539 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧
      (if port p s = 0#64 then Cursor p s base 62 t else Cursor p s base 47 t) ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,count,grants,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_load_port_count entry family6
  by_cases zero : port p s = 0#64
  · obtain ⟨branch,next⟩ := c.equalAt (j := (62 : SiteIndex)) entry .x5 .zero (port p s) 0 true 44
      (by simpa [prepared,Gpr.read,read_put_other] using r5) rfl rfl (by simp [zero]) rfl
    refine ⟨u,v,_,_,path.append branch,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simp only [List.length_append,List.length_singleton]; omega
    · intro ev member
      simp only [List.mem_append,List.mem_singleton] at member
      rcases member with old | rfl
      · exact grants ev old
      · exact caller_granted_register_site entry 46 rfl
    · simpa [zero] using next
    · exact memory
    · exact present.jumpTo _
    all_goals simp [jumpTo,read_put_other,memory,r9,r18,r22,r19,r20,r5]
  · obtain ⟨branch,next⟩ := c.equalAt (j := (47 : SiteIndex)) entry .x5 .zero (port p s) 0 false 44
      (by simpa [prepared,Gpr.read,read_put_other] using r5) rfl rfl (by simp [zero]) rfl
    refine ⟨u,v,_,_,path.append branch,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simp only [List.length_append,List.length_singleton]; omega
    · intro ev member
      simp only [List.mem_append,List.mem_singleton] at member
      rcases member with old | rfl
      · exact grants ev old
      · exact caller_granted_register_site entry 46 rfl
    · simpa [zero] using next
    · exact memory
    · exact present.jumpTo _
    all_goals simp [jumpTo,read_put_other,memory,r9,r18,r22,r19,r20,r5]



theorem ipv6_zero_returns_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (zero : port p s = 0#64) :
    ∃ first old t trace, Replay p base (link s) s trace t ∧ trace.length ≤ 14555 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Frame p s t ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = some (firstCode p first) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      Frame p s first ∧ FirstLoans s base first true ∧ first.mem = (spillMemory p s 13).mem ∧
      first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p first old ∧ t.mem = old.mem := by
  obtain ⟨first,old,mid,trace,path,count,grants,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_port_dispatch_count entry family6
  have cursor : Cursor p s base 62 mid := by simpa [zero] using c
  have intact : SpillIntact p s mid := spill_intact_memory spill memory
  obtain ⟨t,tail,tailPath,tailCount,tailGrants,frame,pc,value,stack,saved,mem⟩ := finish_status_count entry cursor _ r22 intact
  refine ⟨first,old,t,_,path.append tailPath,?_,?_,frame,pc,value,stack,saved,firstFrame,firstLoans,firstMemory,firstState,ready,result,mem.trans memory⟩
  · simp only [List.length_append,tailCount]; omega
  · intro ev member
    simp only [List.mem_append] at member
    exact member.elim (grants ev) (tailGrants ev)


theorem ipv6_zero_completed_granted {p : Placement} {s t : Machine} {base : Address}
    {trace : List Event} (entry : Entry p s base)
    (family6 : family p s = 6#64) (zero : port p s = 0#64)
    (done : Completed p base s t trace) :
    trace.length ≤ 14555 ∧ ∀ e ∈ trace, EventGranted p s base e := by
  obtain ⟨first,old,expected,expectedTrace,path,count,grants,frame,pc,value,stack,saved,
    firstFrame,firstLoans,firstMemory,firstState,ready,result,mem⟩ :=
    ipv6_zero_returns_count entry family6 zero
  have ⟨sameTrace,sameState⟩ := completed_trace_unique ⟨path,pc⟩ done
  rw [← sameTrace]
  exact ⟨count,grants⟩


theorem ipv6_port_width_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ trace.length ≤ 14543 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Cursor p s base 51 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x5 = some (port p s) ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,count,grants,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_port_dispatch_count entry family6
  have c47 : Cursor p s base 47 t := by simpa [nonzero] using c
  obtain ⟨a,c48⟩ := c47.addAt (j := (48 : SiteIndex)) entry .x21 .zero 0 2 rfl rfl rfl
  obtain ⟨b,c49⟩ := c48.addAt (j := (49 : SiteIndex)) entry .x17 .zero 0 256 rfl rfl rfl
  by_cases small : (port p s).toNat < 256
  · obtain ⟨branch,c50⟩ := c49.orderAt (j := (50 : SiteIndex)) entry .x5 .x17 (port p s) 256 false false 6
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [small] <;> omega) rfl
    obtain ⟨last,c51⟩ := c50.addAt (j := (51 : SiteIndex)) entry .x21 .zero 0 1 rfl rfl rfl
    refine ⟨u,v,_,_,(((path.append a).append b).append branch).append last,?_,?_,c51,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simp only [List.length_append,List.length_singleton]; omega
    · intro ev member
      simp only [List.mem_append,List.mem_singleton] at member
      rcases member with (((old | rfl) | rfl) | rfl) | rfl
      · exact grants ev old
      · exact caller_granted_register_site entry 47 rfl
      · exact caller_granted_register_site entry 48 rfl
      · exact caller_granted_register_site entry 49 rfl
      · exact caller_granted_register_site entry 50 rfl
    · exact memory
    · exact (((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).jumpTo _).writeAdvance _ _ _ _ _
    all_goals simp [portWidth,small,jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5]
  · obtain ⟨branch,c51⟩ := c49.orderAt (j := (51 : SiteIndex)) entry .x5 .x17 (port p s) 256 false true 6
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [small] <;> omega) rfl
    refine ⟨u,v,_,_,((path.append a).append b).append branch,?_,?_,c51,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simp only [List.length_append,List.length_singleton]; omega
    · intro ev member
      simp only [List.mem_append,List.mem_singleton] at member
      rcases member with ((old | rfl) | rfl) | rfl
      · exact grants ev old
      · exact caller_granted_register_site entry 47 rfl
      · exact caller_granted_register_site entry 48 rfl
      · exact caller_granted_register_site entry 49 rfl
    · exact memory
    · exact ((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).jumpTo _
    all_goals simp [portWidth,small,jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5]



theorem ipv6_store_arguments_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ trace.length ≤ 14546 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Cursor p s base 54 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      t.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x11 = some (port p s) ∧ t.regs.get? .x12 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,count,grants,c,memory,present,r9,r18,r22,r19,r20,r5,r21,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_port_width_count entry family6 nonzero
  obtain ⟨a,c52⟩ := c.stackAddressAt (j := (52 : SiteIndex)) entry .x10 112 rfl rfl
  obtain ⟨b,c53⟩ := c52.moveAt (j := (53 : SiteIndex)) entry .x11 .x5 (port p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5) rfl rfl
  obtain ⟨d,c54⟩ := c53.moveAt (j := (54 : SiteIndex)) entry .x12 .x21 (portWidth p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r21) rfl rfl
  refine ⟨u,v,_,_,((path.append a).append b).append d,?_,?_,c54,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · intro ev member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with ((old | rfl) | rfl) | rfl
    · exact grants ev old
    · exact caller_granted_register_site entry 51 rfl
    · exact caller_granted_register_site entry 52 rfl
    · exact caller_granted_register_site entry 53 rfl
  · exact memory
  · exact ((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5,r21]



theorem ipv6_enters_store_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ trace.length ≤ 14547 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Frame p s t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .PC = some (storeBEPC base) ∧ t.regs.get? .x1 = some (resumePC base 150) ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some (firstCode p u) ∧
      t.regs.get? .x19 = some (base - 3056#64) ∧ t.regs.get? .x20 = some 4 ∧
      t.regs.get? .x21 = some (portWidth p s) ∧ t.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x11 = some (port p s) ∧ t.regs.get? .x12 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,count,grants,c,memory,present,r9,r18,r22,r19,r20,r21,r10,r11,r12,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_store_arguments_count entry family6 nonzero
  obtain ⟨call,frame,pc,ret,_⟩ := enter_store_be entry c.frame 54 c.pc (-4966) rfl rfl rfl (store_be_halfword entry)
  refine ⟨u,v,_,_,path.append call,?_,?_,frame,?_,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · intro ev member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with old | rfl
    · exact grants ev old
    · exact caller_granted_register_site entry 54 rfl
  · exact memory
  · exact present.enterStoreBE _ _
  all_goals simp [enterStoreBE,read_put_other,memory,c.stack,r9,r18,r22,r19,r20,r21,r10,r11,r12]


theorem ipv6_after_store_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v storeInput t trace, Replay p base (Discv5.LogDistance.RISCV64.link s) s trace t ∧ trace.length ≤ 14562 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Cursor p s base 55 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧
      storeInput.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      storeInput.regs.get? .x11 = some (port p s) ∧ storeInput.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p v).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output storeInput).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer storeInput + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue storeInput)
            (Discv5.StoreBE.RISCV64.output storeInput).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨u,v,w,pretrace,path,precount,grants,frame,memory,present,pc,ret,sp,r9,r18,r22,r19,r20,r21,pointer,value,length,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ :=
    ipv6_enters_store_count entry family6 nonzero
  obtain ⟨t,child,childPath,call,next,kept,returned,stackEq,count,tableSame,bytes⟩ :=
    ipv4_store_call entry frame pc ret sp pointer value length
  have storeReady := ipv4_store_entry entry frame pc ret sp pointer value length
  have childBound := endpoint_store_child_bounded storeReady call length
  have childGrants := endpoint_store_granted entry pointer length storeReady call
  have pc' : t.regs.get? .PC = some (sitePC base 55) := by simpa [resumePC,sitePC,siteAt,sites] using returned
  have stack' : t.regs.get? .x2 = some (localStack s).base := stackEq.trans sp
  refine ⟨u,v,w,t,_,path.append childPath,?_,?_,⟨next,pc',stack'⟩,store_saved_present present kept,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,bytes,?_⟩
  · simp only [List.length_append,List.length_map]; omega
  · intro ev member
    simp only [List.mem_append,List.mem_map] at member
    rcases member with old | ⟨access,seen,rfl⟩
    · exact grants ev old
    · exact childGrants access seen
  · exact (kept.protectedRegisters .x9 rfl).trans r9
  · exact (kept.protectedRegisters .x18 rfl).trans r18
  · exact (kept.protectedRegisters .x22 rfl).trans r22
  · exact (kept.protectedRegisters .x19 rfl).trans r19
  · exact (kept.protectedRegisters .x20 rfl).trans r20
  · exact (kept.protectedRegisters .x21 rfl).trans r21
  · intro a hit
    rw [tableSame a hit]
    change (w.mem[(p.physical a).toNat]?).getD 0 = (v.mem[(p.physical a).toNat]?).getD 0
    rw [memory]
  · exact store_spill_preserved entry pointer length storeReady call (spill_intact_memory spill memory)


theorem ipv6_second_arguments_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v w t trace, Replay p base (link s) s trace t ∧ trace.length ≤ 14567 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Cursor p s base 60 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧
      t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some (base - 3056#64) ∧
      t.regs.get? .x12 = some 4 ∧ t.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x14 = some (portWidth p s) ∧ Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧
      w.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      w.regs.get? .x11 = some (port p s) ∧ w.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p v).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output w).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer w + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue w)
            (Discv5.StoreBE.RISCV64.output w).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨u,v,w,z,trace,path,count,grants,c,present,r9,r18,r22,r19,r20,r21,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,same,bytes,spill⟩ :=
    ipv6_after_store_count entry family6 nonzero
  obtain ⟨a,c56⟩ := c.moveAt (j := (56 : SiteIndex)) entry .x10 .x9 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using r9) rfl rfl
  obtain ⟨b,c57⟩ := c56.moveAt (j := (57 : SiteIndex)) entry .x11 .x19 (base - 3056#64)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r19) rfl rfl
  obtain ⟨d,c58⟩ := c57.moveAt (j := (58 : SiteIndex)) entry .x12 .x20 4
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r20) rfl rfl
  obtain ⟨e,c59⟩ := c58.stackAddressAt (j := (59 : SiteIndex)) entry .x13 112 rfl rfl
  obtain ⟨f,c60⟩ := c59.moveAt (j := (60 : SiteIndex)) entry .x14 .x21 (portWidth p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r21) rfl rfl
  refine ⟨u,v,w,_,_,((((path.append a).append b).append d).append e).append f,?_,?_,c60,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,?_,?_⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · intro ev member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with ((((old | rfl) | rfl) | rfl) | rfl) | rfl
    · exact grants ev old
    · exact caller_granted_register_site entry 55 rfl
    · exact caller_granted_register_site entry 56 rfl
    · exact caller_granted_register_site entry 57 rfl
    · exact caller_granted_register_site entry 58 rfl
    · exact caller_granted_register_site entry 59 rfl
  · exact ((((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22,r19,r20,r21]
  · intro address hit
    exact same address hit
  · exact bytes
  · exact spill


theorem ipv6_enters_second_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v w t trace, Replay p base (link s) s trace t ∧ trace.length ≤ 14568 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Frame p s t ∧ SavedPresent t ∧
      t.regs.get? .PC = some (entrySetPC base) ∧ t.regs.get? .x1 = some (resumePC base 164) ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some (firstCode p u) ∧
      t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some (base - 3056#64) ∧
      t.regs.get? .x12 = some 4 ∧ t.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x14 = some (portWidth p s) ∧ Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧
      w.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      w.regs.get? .x11 = some (port p s) ∧ w.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p v).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output w).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer w + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue w)
            (Discv5.StoreBE.RISCV64.output w).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨u,v,w,z,trace,path,count,grants,c,present,r9,r18,r22,r10,r11,r12,r13,r14,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,same,bytes,spill⟩ :=
    ipv6_second_arguments_count entry family6 nonzero
  obtain ⟨call,frame,pc,ret,_⟩ := enter_entry_set entry c.frame 60 c.pc (-708) rfl rfl rfl (entry_set_halfword entry)
  refine ⟨u,v,w,_,_,path.append call,?_,?_,frame,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,?_,?_⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · intro ev member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with old | rfl
    · exact grants ev old
    · exact caller_granted_register_site entry 60 rfl
  · exact ((present.put .nextPC _).put .x1 _).put .PC _
  all_goals try simp [enterEntrySet,read_put_other,c.stack,r9,r18,r22,r10,r11,r12,r13,r14]
  · exact same
  · exact bytes
  · exact spill


theorem ipv6_after_second_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ first old storeInput second t pretrace child,
      Replay p base (link s) s (pretrace ++ child.map Event.entrySet) t ∧ pretrace.length ≤ 14568 ∧ child.length ≤ 14504 ∧ (∀ e ∈ pretrace ++ child.map Event.entrySet, EventGranted p s base e) ∧ Cursor p s base 61 t ∧
      Frame p s second ∧ second.regs.get? .x10 = some (stateAddress s) ∧ second.regs.get? .x11 = some (base - 3056#64) ∧
      second.regs.get? .x12 = some 4 ∧ second.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      second.regs.get? .x14 = some (portWidth p s) ∧
      t.regs.get? .x22 = some (firstCode p first) ∧
      Frame p s first ∧ FirstLoans s base first true ∧ first.mem = (spillMemory p s 13).mem ∧ first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p first old ∧ Discv5.EntrySet.RISCV64.Entry p second (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) second t child ∧ Discv5.EntrySet.RISCV64.Result p second t ∧
      (∀ a, (table s).Contains a → (view p second).byteAt a = (view p old).byteAt a) ∧
      storeInput.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      storeInput.regs.get? .x11 = some (port p s) ∧ storeInput.regs.get? .x12 = some (portWidth p s) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output storeInput).size,
        (view p second).byteAt (Discv5.StoreBE.RISCV64.pointer storeInput + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue storeInput)
            (Discv5.StoreBE.RISCV64.output storeInput).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨first,old,storeInput,second,pretrace,path,count,grants,frame,saved,pc,ret,sp,r9,r18,r22,state,key,keySize,value,valueSize,firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,pointer,storeValue,storeLength,same,bytes,spill⟩ :=
    ipv6_enters_second_count entry family6 nonzero
  have ready := ipv6_second_entry entry frame saved pc ret sp state key keySize value valueSize firstState same firstReady firstResult
  obtain ⟨t,child,pathChild,done,result,returned,stackEq,savedRegs,bound⟩ :=
    ipv6_second_child entry frame saved pc ret sp state key keySize value valueSize firstState same firstReady firstResult
  have frame' := ipv4_child_return_frame frame sp state ready done
  have pc' : t.regs.get? .PC = some (sitePC base 61) := by simpa [resumePC,sitePC,siteAt,sites] using returned
  have stack' : t.regs.get? .x2 = some (localStack s).base := stackEq.trans sp
  have r22' : t.regs.get? .x22 = some (firstCode p first) := by
    have h := savedRegs 7 (by decide)
    simpa [Discv5.Bucket.RISCV64.savedGpr,r22] using h
  have allGrants : ∀ e ∈ pretrace ++ child.map Event.entrySet, EventGranted p s base e := by
    intro e member
    simp only [List.mem_append,List.mem_map] at member
    rcases member with old | ⟨access,seen,rfl⟩
    · exact grants e old
    · exact udp6_entry_child_granted entry sp state key keySize value valueSize ready done access seen
  exact ⟨first,old,storeInput,second,t,pretrace,child,path.append pathChild,count,bound,allGrants,⟨frame',pc',stack'⟩,
    frame,state,key,keySize,value,valueSize,r22',firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,ready,done,result,same,pointer,storeValue,storeLength,bytes,child_spill_preserved entry sp state ready done spill⟩



theorem ipv6_nonzero_returns_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ first old storeInput second mid t trace,
      Replay p base (link s) s trace t ∧ trace.length ≤ 29089 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Frame p s t ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = some (firstCode p first ||| firstCode p second) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      Frame p s first ∧ FirstLoans s base first true ∧ first.mem = (spillMemory p s 13).mem ∧
      first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p first old ∧ Frame p s second ∧ second.regs.get? .x10 = some (stateAddress s) ∧
      second.regs.get? .x11 = some (base - 3056#64) ∧ second.regs.get? .x12 = some 4 ∧
      second.regs.get? .x13 = some ((localStack s).base + 112#64) ∧ second.regs.get? .x14 = some (portWidth p s) ∧
      Discv5.EntrySet.RISCV64.Entry p second (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p second mid ∧ t.mem = mid.mem ∧
      (∀ a, (table s).Contains a → (view p second).byteAt a = (view p old).byteAt a) ∧
      storeInput.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      storeInput.regs.get? .x11 = some (port p s) ∧ storeInput.regs.get? .x12 = some (portWidth p s) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output storeInput).size,
        (view p second).byteAt (Discv5.StoreBE.RISCV64.pointer storeInput + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue storeInput)
            (Discv5.StoreBE.RISCV64.output storeInput).size)[i.val]'(by simp [i.isLt])) := by
  obtain ⟨first,old,storeInput,second,mid,pretrace,child,path,count,childCount,grants,c,frame,state,key,keySize,value,valueSize,r22,firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,ready,done,result,same,pointer,storeValue,storeLength,bytes,spill⟩ :=
    ipv6_after_second_count entry family6 nonzero
  have r10 : mid.regs.get? .x10 = some (firstCode p second) := result.1
  obtain ⟨t,tail,tailPath,tailCount,tailGrants,finalFrame,pc,rv,stack,saved,mem⟩ :=
    finish_after_second_count entry c _ _ r22 r10 spill
  refine ⟨first,old,storeInput,second,mid,t,_,path.append tailPath,?_,?_,finalFrame,pc,rv,stack,saved,
    firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,frame,state,key,keySize,value,valueSize,ready,result,mem,same,pointer,storeValue,storeLength,bytes⟩
  · simp only [List.length_append,List.length_map,tailCount]; omega
  · intro ev member
    simp only [List.mem_append] at member
    rcases member with (old | childEvent) | tailEvent
    · exact grants ev (List.mem_append_left _ old)
    · exact grants ev (List.mem_append_right _ childEvent)
    · exact tailGrants ev tailEvent


end Discv5.SetEndpoint.RISCV64
