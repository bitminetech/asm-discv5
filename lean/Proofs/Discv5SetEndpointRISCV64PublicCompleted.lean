import Proofs.Discv5SetEndpointRISCV64PublicTail

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem register_trace_equal (s t : Machine) (base : Address) (indices : List SiteIndex)
    (plain : ∀ i ∈ indices, dataSite i = false) :
    registerTrace s base indices = registerTrace t base indices := by
  apply List.map_congr_left
  intro i member
  exact congrArg Event.caller (register_observation_public i (plain i member))

theorem restore_trace_equal {s t a b : Machine} {base : Address}
    (sp : a.regs.get? .x2 = b.regs.get? .x2) (n : Nat) (fit : n ≤ 13) :
    restoreTrace s a base n fit = restoreTrace t b base n fit := by
  apply List.map_congr_left
  intro i _
  congr 1
  have stack := (restored_keep s a base i .x2 (.inl rfl)).trans
    (sp.trans (restored_keep t b base i .x2 (.inl rfl)).symm)
  have opcode := (restore_opcode i (by omega) ⟨63 + i, by have := i.isLt; omega⟩ rfl).2.2
  simp [observation,observe,opcode,baseRegister,stack]

theorem exit_trace_equal {s t a b : Machine} {base : Address}
    (sp : a.regs.get? .x2 = b.regs.get? .x2) :
    exitTrace s a base = exitTrace t b base := by
  simp only [exitTrace,restore_trace_equal (s := s) (t := t) (base := base) sp 13 (by decide),
    plain_observation (restored t b base 13) base 76 rfl,
    plain_observation (advanceData (restored t b base 13) (base + 202#64) .x2 (stackPointer t)) base 77 rfl]

theorem finish_status_public {p q : Placement} {s t a b : Machine} {base : Address}
    (left : Entry p s base) (right : Entry q t base)
    (cA : Cursor p s base 62 a) (cB : Cursor q t base 62 b)
    (localEq : (localStack s).base = (localStack t).base)
    {v w : Address} (valueA : a.regs.get? .x22 = some v) (valueB : b.regs.get? .x22 = some w)
    (intactA : SpillIntact p s a) (intactB : SpillIntact q t b) :
    ∃ trace x y, Replay p base (link s) a trace x ∧ x.regs.get? .PC = some (link s) ∧
      Replay q base (link t) b trace y ∧ y.regs.get? .PC = some (link t) := by
  obtain ⟨moveA,nextA⟩ := cA.moveAt (j := (63 : SiteIndex)) left .x10 .x22 v
    (by simpa [prepared,Gpr.read,read_put_other] using valueA) rfl rfl
  obtain ⟨moveB,nextB⟩ := cB.moveAt (j := (63 : SiteIndex)) right .x10 .x22 w
    (by simpa [prepared,Gpr.read,read_put_other] using valueB) rfl rfl
  obtain ⟨x,endA,frameA,pcA,_⟩ := exit_endpoint left nextA.frame
    (by simpa [sitePC,siteAt,sites] using nextA.pc) nextA.stack (spill_intact_memory intactA rfl)
  obtain ⟨y,endB,frameB,pcB,_⟩ := exit_endpoint right nextB.frame
    (by simpa [sitePC,siteAt,sites] using nextB.pc) nextB.stack (spill_intact_memory intactB rfl)
  refine ⟨_,x,y,moveA.append endA,pcA,?_,pcB⟩
  have sp := nextA.stack.trans ((congrArg some localEq).trans nextB.stack.symm)
  rw [plain_observation b base 62 rfl,exit_trace_equal (s := s) (t := t) (base := base) sp]
  exact moveB.append endB

theorem nonzero_tail_public {p q : Placement}
    {s t startA startB firstA firstB oldA oldB : Machine} {base : Address} (v6 : Bool)
    (left : Entry p s base) (right : Entry q t base) (same : SamePublic p q s t)
    (setupA : PortSetup p s base startA firstA oldA v6)
    (setupB : PortSetup q t base startB firstB oldB v6)
    (firstPublic : Discv5.EntrySet.RISCV64.SamePublic p q firstA firstB) :
    ∃ trace x y, Replay p base (link s) startA trace x ∧ x.regs.get? .PC = some (link s) ∧
      Replay q base (link t) startB trace y ∧ y.regs.get? .PC = some (link t) := by
  obtain ⟨storeA,outA,secondA,midA,storeTraceA,childA,runA,storeSPA,storeRetA,storeReadyA,storeDoneA,
    secondSPA,secondRetA,cA,frameA,stateA,keyA,sizeA,valueA,widthA,statusA,
    firstFrameA,firstLoansA,firstMemA,firstStateA,firstReadyA,firstResultA,readyA,doneA,resultA,
    retainedA,pointerA,portA,portWidthA,bytesA,spillA⟩ := port_public_after_second left v6 setupA
  obtain ⟨storeB,outB,secondB,midB,storeTraceB,childB,runB,storeSPB,storeRetB,storeReadyB,storeDoneB,
    secondSPB,secondRetB,cB,frameB,stateB,keyB,sizeB,valueB,widthB,statusB,
    firstFrameB,firstLoansB,firstMemB,firstStateB,firstReadyB,firstResultB,readyB,doneB,resultB,
    retainedB,pointerB,portB,portWidthB,bytesB,spillB⟩ := port_public_after_second right v6 setupB
  have localEq : (localStack s).base = (localStack t).base := by simp [localStack,same.stack]
  have stores := store_child_public_trace pointerA pointerB portWidthA portWidthB localEq same.port
    (storeSPA.trans ((congrArg some localEq).trans storeSPB.symm))
    (by simp [link,storeRetA,storeRetB]) storeReadyA storeReadyB same.storeLayout storeDoneA storeDoneB
  have keys := retained_public_keys left right firstStateA firstStateB stateA stateB retainedA retainedB
    firstReadyA firstReadyB firstResultA firstResultB firstPublic
  have secondPublic := second_child_public v6 left right frameA frameB keyA keyB sizeA sizeB valueA valueB widthA widthB
    localEq same.port (by simp [Discv5.EntrySet.RISCV64.stackPointer,secondSPA,secondSPB,localEq])
    (by simp [link,secondRetA,secondRetB]) (by
      rw [child_state_eq stateA,child_state_eq stateB]
      exact same.state) keys
  have children := _root_.RISCV64.discv5_entry_set.equal.publicTrace p q secondA secondB (entrySetPC base)
    midA midB childA childB readyA readyB secondPublic doneA doneB
  obtain ⟨combineA,cA'⟩ := cA.orAt (j := (62 : SiteIndex)) left .x22 .x22 .x10 (firstCode p firstA) (firstCode p secondA)
    (by simpa [prepared,Gpr.read,read_put_other] using statusA)
    (by simpa [prepared,Gpr.read,read_put_other] using resultA.1) rfl rfl
  obtain ⟨combineB,cB'⟩ := cB.orAt (j := (62 : SiteIndex)) right .x22 .x22 .x10 (firstCode q firstB) (firstCode q secondB)
    (by simpa [prepared,Gpr.read,read_put_other] using statusB)
    (by simpa [prepared,Gpr.read,read_put_other] using resultB.1) rfl rfl
  obtain ⟨tail,x,y,endA,pcA,endB,pcB⟩ := finish_status_public left right cA' cB' localEq
    (v := firstCode p firstA ||| firstCode p secondA) (w := firstCode q firstB ||| firstCode q secondB)
    (by simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put])
    (by simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put])
    (spill_intact_memory spillA rfl) (spill_intact_memory spillB rfl)
  have registers : registerTrace s base [55,56,57,58,59,60] = registerTrace t base [55,56,57,58,59,60] := by
    apply register_trace_equal
    intro i member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have headTrace : toStoreTrace p s base = toStoreTrace q t base := by
    simp only [toStoreTrace,widthTrace,same.port]
    have one : registerTrace s base [47,48,49] = registerTrace t base [47,48,49] := by
      apply register_trace_equal
      intro i member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl <;> rfl
    have two : registerTrace s base [50] = registerTrace t base [50] := by
      simp only [registerTrace,List.map_cons,List.map_nil,plain_observation t base 50 rfl]
    have three : registerTrace s base [51,52,53,54] = registerTrace t base [51,52,53,54] := by
      apply register_trace_equal
      intro i member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
    rw [one,two,three]
  refine ⟨_,x,y,(runA.append combineA).append endA,pcA,?_,pcB⟩
  rw [headTrace,stores,registers,children,plain_observation midB base 61 rfl]
  exact (runB.append combineB).append endB

def DispatchPublicTrace (p : Placement) (s : Machine) (base : Address) (v6 : Bool)
    (child : List Discv5.EntrySet.RISCV64.Access) : List Event :=
  (if v6 then ipv6EntryPublicTrace p s base else ipv4EntryPublicTrace p s base) ++ child.map Event.entrySet ++
  (if v6 then ipv6PortSetupTail s base else ipv4PortSetupTail s base) ++
  [.caller (observation (put s .x18 (endpointAddress s)) base 45), .caller (observation s base 46)]

theorem dispatch_public_trace_equal {p q : Placement} {s t : Machine} {base : Address} (v6 : Bool)
    (same : SamePublic p q s t) {childA childB : List Discv5.EntrySet.RISCV64.Access}
    (children : childA = childB) :
    DispatchPublicTrace p s base v6 childA = DispatchPublicTrace q t base v6 childB := by
  have port : observation (put s .x18 (endpointAddress s)) base 45 =
      observation (put t .x18 (endpointAddress t)) base 45 :=
    port_observation_public (by simp [read_put,same.endpoint])
  have h4 := ipv4_entry_public_trace_equal (p := p) (q := q) (base := base) same.stack same.endpoint
  have h6 := ipv6_entry_public_trace_equal (p := p) (q := q) (base := base) same.stack same.endpoint
  cases v6 <;> simp only [DispatchPublicTrace,Bool.false_eq_true,if_false,if_true,h4,h6,children,port,
    ipv4PortSetupTail,ipv6PortSetupTail,plain_observation t base 27 rfl,plain_observation t base 28 rfl,
    plain_observation t base 29 rfl,plain_observation t base 30 rfl,plain_observation t base 31 rfl,
    plain_observation t base 41 rfl,plain_observation t base 42 rfl,plain_observation t base 43 rfl,
    plain_observation t base 44 rfl,plain_observation t base 46 rfl]

theorem dispatch_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (v6 : Bool) (valid : family p s = if v6 then 6#64 else 4#64) :
    ∃ first old start child, Replay p base (link s) s (DispatchPublicTrace p s base v6 child) start ∧
      first.regs.get? .x2 = some (localStack s).base ∧
      first.regs.get? .x1 = some (resumePC base (if v6 then 106 else 62)) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) first old child ∧
      Frame p s first ∧ FirstLoans s base first v6 ∧ first.mem = (spillMemory p s 13).mem ∧
      first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧
      (port p s = 0#64 → Cursor p s base 62 start ∧
        start.regs.get? .x22 = some (firstCode p first) ∧ SpillIntact p s start) ∧
      (port p s ≠ 0#64 → PortSetup p s base start first old v6) := by
  cases v6
  case false =>
    obtain ⟨u,v,child,t,path,sp,ret,done,c,memory,present,r9,r18,r22,r19,r20,r5,frame,loans,firstMemory,state,ready,result,spill⟩ :=
      ipv4_port_dispatch_public entry valid
    refine ⟨u,v,t,child,path,sp,ret,done,frame,loans,firstMemory,state,ready,?_,?_⟩
    · intro zero
      exact ⟨by simpa [zero] using c,r22,spill_intact_memory spill memory⟩
    · intro nonzero
      exact ⟨by simpa [nonzero] using c,memory,present,r9,r18,r22,r19,r20,r5,frame,loans,firstMemory,state,ready,result,spill⟩
  case true =>
    obtain ⟨u,v,child,t,path,sp,ret,done,c,memory,present,r9,r18,r22,r19,r20,r5,frame,loans,firstMemory,state,ready,result,spill⟩ :=
      ipv6_port_dispatch_public entry valid
    refine ⟨u,v,t,child,path,sp,ret,done,frame,loans,firstMemory,state,ready,?_,?_⟩
    · intro zero
      exact ⟨by simpa [zero] using c,r22,spill_intact_memory spill memory⟩
    · intro nonzero
      exact ⟨by simpa [nonzero] using c,memory,present,r9,r18,r22,r19,r20,r5,frame,loans,firstMemory,state,ready,result,spill⟩

theorem supported_completed_public {p q : Placement} {s t : Machine} {base : Address} (v6 : Bool)
    (left : Entry p s base) (right : Entry q t base) (same : SamePublic p q s t)
    (valid : family p s = if v6 then 6#64 else 4#64) :
    ∃ trace x y, Completed p base s x trace ∧ Completed q base t y trace := by
  obtain ⟨firstA,oldA,startA,childA,runA,spA,retA,doneA,frameA,loansA,memA,stateA,readyA,zeroA,nonzeroA⟩ :=
    dispatch_public left v6 valid
  obtain ⟨firstB,oldB,startB,childB,runB,spB,retB,doneB,frameB,loansB,memB,stateB,readyB,zeroB,nonzeroB⟩ :=
    dispatch_public right v6 (same.family.symm.trans valid)
  have localEq : (localStack s).base = (localStack t).base := by simp [localStack,same.stack]
  have stackEq : Discv5.EntrySet.RISCV64.stackPointer firstA = Discv5.EntrySet.RISCV64.stackPointer firstB := by
    simp [Discv5.EntrySet.RISCV64.stackPointer,spA,spB,localEq]
  have linkEq : link firstA = link firstB := by simp [link,retA,retB]
  have firstPublic := first_child_public v6 left right frameA frameB loansA loansB memA memB
    stateA stateB same.state same.endpoint stackEq linkEq same.keys
  have children := _root_.RISCV64.discv5_entry_set.equal.publicTrace p q firstA firstB (entrySetPC base)
    oldA oldB childA childB readyA readyB firstPublic doneA doneB
  have heads := dispatch_public_trace_equal v6 (base := base) same children
  rw [heads] at runA
  by_cases zero : port p s = 0#64
  · obtain ⟨cA,valueA,spillA⟩ := zeroA zero
    obtain ⟨cB,valueB,spillB⟩ := zeroB (same.port.symm.trans zero)
    obtain ⟨tail,x,y,endA,pcA,endB,pcB⟩ := finish_status_public left right cA cB localEq valueA valueB spillA spillB
    exact ⟨_,x,y,⟨runA.append endA,pcA⟩,⟨runB.append endB,pcB⟩⟩
  · obtain ⟨tail,x,y,endA,pcA,endB,pcB⟩ := nonzero_tail_public v6 left right same
      (nonzeroA zero) (nonzeroB (by rwa [←same.port])) firstPublic
    exact ⟨_,x,y,⟨runA.append endA,pcA⟩,⟨runB.append endB,pcB⟩⟩

theorem unsupported_dispatch_public {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (not4 : family p s ≠ 4#64) (not6 : family p s ≠ 6#64) :
    ∃ t, Replay p base (link s) s (familyPublicTrace p s base ++ registerTrace s base [32,33]) t ∧
      Cursor p s base 62 t ∧ t.regs.get? .x22 = some 0 ∧ SpillIntact p s t := by
  obtain ⟨u,start,c,r9,r18,r22,r5,present,memory⟩ := family_dispatch_public entry
  have c32 : Cursor p s base 32 u := by simpa [not4] using c
  obtain ⟨init,c33⟩ := c32.addAt (j := (33 : SiteIndex)) entry .x17 .zero 0 6 rfl rfl rfl
  obtain ⟨branch,c62⟩ := c33.notEqualAt (j := (62 : SiteIndex)) entry .x5 .x17 (family p s) 6 true 88
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [not6]) rfl
  have run := start.append (init.append branch)
  simp only [plain_observation s base 32 rfl,plain_observation s base 33 rfl] at run
  refine ⟨_,run,c62,?_,spill_initial memory⟩
  simpa [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r22

theorem unsupported_completed_public {p q : Placement} {s t : Machine} {base : Address}
    (left : Entry p s base) (right : Entry q t base) (same : SamePublic p q s t)
    (not4 : family p s ≠ 4#64) (not6 : family p s ≠ 6#64) :
    ∃ trace x y, Completed p base s x trace ∧ Completed q base t y trace := by
  obtain ⟨a,pathA,cA,valueA,spillA⟩ := unsupported_dispatch_public left not4 not6
  obtain ⟨b,pathB,cB,valueB,spillB⟩ :=
    unsupported_dispatch_public right (by rwa [←same.family]) (by rwa [←same.family])
  have localEq : (localStack s).base = (localStack t).base := by simp [localStack,same.stack]
  have equalHead := family_public_trace_equal (p := p) (q := q) (base := base) same.stack same.endpoint
  have equalTail : registerTrace s base [32,33] = registerTrace t base [32,33] := by
    simp only [registerTrace,List.map_cons,List.map_nil,plain_observation t base 32 rfl,
      plain_observation t base 33 rfl]
  obtain ⟨trace,x,y,endA,pcA,endB,pcB⟩ := finish_status_public left right cA cB localEq valueA valueB spillA spillB
  rw [equalHead,equalTail] at pathA
  exact ⟨_,x,y,⟨pathA.append endA,pcA⟩,⟨pathB.append endB,pcB⟩⟩

theorem completed_public_trace {p q : Placement} {s t x y : Machine} {base : Address} {a b : List Event}
    (left : Entry p s base) (right : Entry q t base) (same : SamePublic p q s t)
    (doneA : Completed p base s x a) (doneB : Completed q base t y b) : a = b := by
  have witness : ∃ trace x y, Completed p base s x trace ∧ Completed q base t y trace := by
    by_cases family4 : family p s = 4#64
    · exact supported_completed_public false left right same family4
    · by_cases family6 : family p s = 6#64
      · exact supported_completed_public true left right same family6
      · exact unsupported_completed_public left right same family4 family6
  obtain ⟨trace,x',y',commonA,commonB⟩ := witness
  exact (completed_trace_unique doneA commonA).1.trans (completed_trace_unique doneB commonB).1.symm

end Discv5.SetEndpoint.RISCV64
