import Proofs.Discv5SetEndpointRISCV64IPv6Port

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.EntrySet (keyCapacity valueCapacity)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem second6_key {base : Address} {u : Machine}
    (key : u.regs.get? .x11 = some (base - 3056#64)) (size : u.regs.get? .x12 = some 4) :
    Discv5.EntrySet.RISCV64.keyLoan u = literalRegion base expectedUDP6 := by
  simp only [Discv5.EntrySet.RISCV64.keyLoan,key,size,Option.getD_some,literalRegion,expectedUDP6]
  rw [BitVec.sub_eq_add_neg]
  rfl


theorem second6_read_inside {p : Placement} {s u : Machine} {base a : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3056#64)) (keySize : u.regs.get? .x12 = some 4)
    (value : u.regs.get? .x13 = some ((localStack s).base + 112#64))
    (valueSize : u.regs.get? .x14 = some (portWidth p s))
    (readable : Discv5.EntrySet.RISCV64.Readable u a) : Readable s base a := by
  obtain ⟨r,member,inside⟩ := readable
  simp only [Discv5.EntrySet.RISCV64.readRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨stack s,by simp [readRegions],child_stack_inside sp inside⟩
  · exact ⟨table s,by simp [readRegions],by simpa [child_table_eq state] using inside⟩
  · exact ⟨literalRegion base expectedUDP6,by simp [readRegions,literals,literalBindings],by simpa [second6_key key keySize] using inside⟩
  · have localHit := (temp_geometry entry).2.2 a (by simpa [second_value value valueSize] using inside)
    exact ⟨stack s,by simp [readRegions],local_stack_inside entry localHit⟩


theorem second6_boundary {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3056#64)) (keySize : u.regs.get? .x12 = some 4)
    (value : u.regs.get? .x13 = some ((localStack s).base + 112#64))
    (valueSize : u.regs.get? .x14 = some (portWidth p s)) :
    Discv5.EntrySet.RISCV64.Boundary p u (entrySetPC base) :=
  child_boundary entry frame (fun _ => child_text_inside)
    (fun _ => second6_read_inside entry sp state key keySize value valueSize)
    (fun _ => child_write_inside sp state)


theorem second6_read_valid {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3056#64)) (keySize : u.regs.get? .x12 = some 4)
    (value : u.regs.get? .x13 = some ((localStack s).base + 112#64))
    (valueSize : u.regs.get? .x14 = some (portWidth p s)) :
    ∀ r ∈ Discv5.EntrySet.RISCV64.readRegions u, r.Valid := by
  intro r member
  simp only [Discv5.EntrySet.RISCV64.readRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (child_stack_geometry entry sp).2.2
  · rw [child_table_eq state]
    exact entry.readValid (table s) (by simp [readRegions])
  · rw [second6_key key keySize]
    exact entry.readValid (literalRegion base expectedUDP6) (by simp [readRegions,literals,literalBindings])
  · rw [second_value value valueSize]
    exact (temp_geometry entry).1


theorem second6_stack_apart {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3056#64)) (keySize : u.regs.get? .x12 = some 4)
    (value : u.regs.get? .x13 = some ((localStack s).base + 112#64))
    (valueSize : u.regs.get? .x14 = some (portWidth p s)) :
    ∀ r ∈ [Discv5.EntrySet.RISCV64.table u,Discv5.EntrySet.RISCV64.keyLoan u,
      Discv5.EntrySet.RISCV64.valueLoan u,Discv5.EntrySet.RISCV64.callerCode (entrySetPC base),
      Discv5.EntrySet.RISCV64.copyCode (entrySetPC base)], (Discv5.EntrySet.RISCV64.stack u).Disjoint r := by
  intro r member a stackInside other
  have own := child_stack_inside sp stackInside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact entry.stackApart (table s) (by simp) a own (by simpa [child_table_eq state] using other)
  · exact entry.stackApart (literalRegion base expectedUDP6) (by simp [literals,literalBindings]) a own
      (by simpa [second6_key key keySize] using other)
  · exact child_stack_temp_apart entry sp a stackInside (by simpa [second_value value valueSize] using other)
  · exact entry.stackApart (entryCode base) (by simp [codeRegions]) a own (by simpa [entryCode,Discv5.EntrySet.RISCV64.callerCode] using other)
  · exact entry.stackApart (copyCode base) (by simp [codeRegions]) a own (by simpa [copyCode,Discv5.EntrySet.RISCV64.copyCode] using other)


theorem second6_table_apart {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3056#64)) (keySize : u.regs.get? .x12 = some 4)
    (value : u.regs.get? .x13 = some ((localStack s).base + 112#64))
    (valueSize : u.regs.get? .x14 = some (portWidth p s)) :
    ∀ r ∈ [Discv5.EntrySet.RISCV64.keyLoan u,Discv5.EntrySet.RISCV64.valueLoan u,
      Discv5.EntrySet.RISCV64.callerCode (entrySetPC base),Discv5.EntrySet.RISCV64.copyCode (entrySetPC base)],
      (Discv5.EntrySet.RISCV64.table u).Disjoint r := by
  intro r member a tableInside other
  have own : (table s).Contains a := by simpa [child_table_eq state] using tableInside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact entry.tableApart (literalRegion base expectedUDP6) (by simp [literals,literalBindings]) a own
      (by simpa [second6_key key keySize] using other)
  · have temp : (portTemp p s).Contains a := by simpa [second_value value valueSize] using other
    have inStack := local_stack_inside entry ((temp_geometry entry).2.2 a temp)
    exact entry.stackApart (table s) (by simp) a inStack own
  · exact entry.tableApart (entryCode base) (by simp [codeRegions]) a own (by simpa [entryCode,Discv5.EntrySet.RISCV64.callerCode] using other)
  · exact entry.tableApart (copyCode base) (by simp [codeRegions]) a own (by simpa [copyCode,Discv5.EntrySet.RISCV64.copyCode] using other)


theorem ipv6_second_entry {p : Placement} {s u first old : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u) (saved : SavedPresent u)
    (pc : u.regs.get? .PC = some (entrySetPC base))
    (ret : u.regs.get? .x1 = some (resumePC base 164))
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3056#64)) (keySize : u.regs.get? .x12 = some 4)
    (value : u.regs.get? .x13 = some ((localStack s).base + 112#64)) (valueSize : u.regs.get? .x14 = some (portWidth p s))
    (firstState : first.regs.get? .x10 = some (stateAddress s))
    (same : ∀ a, (table s).Contains a → (view p u).byteAt a = (view p old).byteAt a)
    (firstReady : Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base))
    (firstResult : Discv5.EntrySet.RISCV64.Result p first old) :
    Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) := by
  have invariant := retained_table_view entry firstState state same firstReady firstResult
  have alignment := child_text_alignment entry
  have stackGeo := child_stack_geometry entry sp
  have returnGeo := second_return_geometry entry
  have keyLoan := second6_key key keySize
  have valueLoan := second_value value valueSize
  have linkEq : Discv5.LogDistance.RISCV64.link u = resumePC base 164 := by
    simp [Discv5.LogDistance.RISCV64.link,ret]
  refine {
    pc := pc
    loaded := child_entry_loaded entry frame
    copyLoaded := child_copy_loaded entry frame
    textValid := child_text_valid entry
    textDisjoint := child_code_disjoint entry
    alignment := alignment.1
    calleeBelow := alignment.2.1
    copyAlignment := alignment.2.2
    stateReg := ?_
    keyReg := ?_
    keyLengthReg := ?_
    valueReg := ?_
    valueLengthReg := ?_
    stackReg := ?_
    stackBelow := stackGeo.1
    stackAligned := stackGeo.2.1
    stateValid := ?_
    stateAligned := ?_
    keySize := ?_
    valueSize := ?_
    countBound := ?_
    slotsValid := ?_
    sorted := ?_
    readValid := second6_read_valid entry sp state key keySize value valueSize
    stackApart := second6_stack_apart entry sp state key keySize value valueSize
    tableApart := second6_table_apart entry state key keySize value valueSize
    saved := saved
    linkReg := ?_
    linkAligned := ?_
    linkExecutable := ?_
    linkOutside := ?_
    platform := second6_boundary entry frame sp state key keySize value valueSize }
  · simpa [child_state_eq state] using state
  · simpa [keyLoan,literalRegion,expectedUDP6,BitVec.sub_eq_add_neg] using key
  · simpa [keyLoan,literalRegion,expectedUDP6] using keySize
  · simpa [valueLoan] using value
  · simpa [valueLoan,portTemp,BitVec.ofNat_toNat,BitVec.setWidth_eq] using valueSize
  · simp [Discv5.EntrySet.RISCV64.stackPointer,sp]
  · simpa [child_state_eq state] using entry.stateValid
  · simpa [child_state_eq state] using entry.stateAligned
  · simp [keyLoan,literalRegion,expectedUDP6,keyCapacity]
  · have width := (temp_geometry entry).2.1
    have bound : (portTemp p s).size ≤ 64 := by omega
    simpa [valueLoan,Discv5.EntrySet.valueCapacity] using bound
  · exact invariant.1
  · exact invariant.2.1
  · exact invariant.2.2.1
  · simpa [linkEq] using ret
  · simpa [linkEq] using returnGeo.1
  · simpa [linkEq] using returnGeo.2.1
  · simpa [linkEq] using returnGeo.2.2


theorem ipv6_second_child {p : Placement} {s u first old : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u) (saved : SavedPresent u)
    (pc : u.regs.get? .PC = some (entrySetPC base))
    (ret : u.regs.get? .x1 = some (resumePC base 164))
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3056#64)) (keySize : u.regs.get? .x12 = some 4)
    (value : u.regs.get? .x13 = some ((localStack s).base + 112#64)) (valueSize : u.regs.get? .x14 = some (portWidth p s))
    (firstState : first.regs.get? .x10 = some (stateAddress s))
    (same : ∀ a, (table s).Contains a → (view p u).byteAt a = (view p old).byteAt a)
    (firstReady : Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base))
    (firstResult : Discv5.EntrySet.RISCV64.Result p first old) :
    ∃ t trace, Replay p base (link s) u (trace.map Event.entrySet) t ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t trace ∧
      Discv5.EntrySet.RISCV64.Result p u t ∧
      t.regs.get? .PC = some (resumePC base 164) ∧ t.regs.get? .x2 = u.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr u i) ∧
      trace.length ≤ 14504 := by
  have ready := ipv6_second_entry entry frame saved pc ret sp state key keySize value valueSize firstState same firstReady firstResult
  obtain ⟨t,trace,done,bound,_⟩ := _root_.RISCV64.discv5_entry_set.equal.termination p u (entrySetPC base) ready
  have abi := _root_.RISCV64.discv5_entry_set.equal.abi p u (entrySetPC base) t trace ready done
  have result := _root_.RISCV64.discv5_entry_set.equal.reference.1 p u (entrySetPC base) t trace ready done
  have linkEq : link u = resumePC base 164 := by simp [link,ret]
  have returned : t.regs.get? .PC = some (resumePC base 164) := by simpa [linkEq] using abi.1
  have inside : entrySetPC base ≠ link s := by
    intro same
    apply entry.linkOutside
    refine ⟨entryCode base,by simp [codeRegions],?_⟩
    rw [← same]
    change (entrySetPC base).toNat ≤ (entrySetPC base).toNat ∧
      (entrySetPC base).toNat < (entrySetPC base).toNat + 256
    omega
  refine ⟨t,trace,?_,done,result,returned,abi.2.1,abi.2.2,bound⟩
  simpa using (Replay.entrySet 164 (by decide) pc inside ret ready done returned (Replay.done t))


theorem ipv6_after_second {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ first old storeInput second t pretrace child,
      Replay p base (link s) s (pretrace ++ child.map Event.entrySet) t ∧ Cursor p s base 61 t ∧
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
  obtain ⟨first,old,storeInput,second,pretrace,path,frame,saved,pc,ret,sp,r9,r18,r22,state,key,keySize,value,valueSize,firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,pointer,storeValue,storeLength,same,bytes,spill⟩ :=
    ipv6_enters_second entry family6 nonzero
  have ready := ipv6_second_entry entry frame saved pc ret sp state key keySize value valueSize firstState same firstReady firstResult
  obtain ⟨t,child,pathChild,done,result,returned,stackEq,savedRegs,bound⟩ :=
    ipv6_second_child entry frame saved pc ret sp state key keySize value valueSize firstState same firstReady firstResult
  have frame' := ipv4_child_return_frame frame sp state ready done
  have pc' : t.regs.get? .PC = some (sitePC base 61) := by simpa [resumePC,sitePC,siteAt,sites] using returned
  have stack' : t.regs.get? .x2 = some (localStack s).base := stackEq.trans sp
  have r22' : t.regs.get? .x22 = some (firstCode p first) := by
    have h := savedRegs 7 (by decide)
    simpa [Discv5.Bucket.RISCV64.savedGpr,r22] using h
  exact ⟨first,old,storeInput,second,t,pretrace,child,path.append pathChild,⟨frame',pc',stack'⟩,
    frame,state,key,keySize,value,valueSize,r22',firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,ready,done,result,same,pointer,storeValue,storeLength,bytes,child_spill_preserved entry sp state ready done spill⟩


theorem second6_input_key {p : Placement} {s second : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s second)
    (key : second.regs.get? .x11 = some (base - 3056#64)) (length : second.regs.get? .x12 = some 4) :
    (Discv5.EntrySet.RISCV64.input p second).key = EthLib.Networking.Enr.KEY_UDP6.data.toList := by
  change Discv5.EntrySet.RISCV64.bytes p second (Discv5.EntrySet.RISCV64.keyLoan second).base
    (Discv5.EntrySet.RISCV64.keyLoan second).size = _
  rw [second6_key key length]
  simpa [literalRegion,expectedUDP6,EthLib.Networking.Enr.KEY_UDP6] using
    literal_bytes entry frame (datum := expectedUDP6) (by simp [literalBindings])

theorem first_ip_bytes {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) (n : Nat) (fits : n ≤ 16) :
    Discv5.EntrySet.RISCV64.bytes p t (endpointAddress s + 16#64) n = (ipBytes p s n).toArray.toList := by
  apply List.ext_getElem
  · simp [Discv5.EntrySet.RISCV64.bytes]
  · intro i left right
    have bound : i < n := by simpa [Discv5.EntrySet.RISCV64.bytes] using left
    have hit : (endpointRegion s).Contains (endpointAddress s + 16#64 + BitVec.ofNat 64 i) := by
      have span := endpoint_span entry 16 n (by omega)
      exact span i bound
    have same := endpoint_byte_preserved entry frame hit
    simp [Discv5.EntrySet.RISCV64.bytes,ipBytes,same]

theorem first_input4 {p : Placement} {s first : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s first) (loans : FirstLoans s base first false) :
    Discv5.EntrySet.RISCV64.input p first =
      ⟨EthLib.Networking.Enr.KEY_IP.data.toList,(ipBytes p s 4).toArray.toList⟩ := by
  have key := literal_bytes entry frame (datum := expectedIP) (by simp [literalBindings])
  have value := first_ip_bytes entry frame 4 (by decide)
  simp only [FirstLoans,Bool.false_eq_true,ite_false] at loans
  simp [Discv5.EntrySet.RISCV64.input,loans.1,loans.2,literalRegion,expectedIP,
    EthLib.Networking.Enr.KEY_IP] at key ⊢
  exact ⟨key,value⟩

theorem first_input6 {p : Placement} {s first : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s first) (loans : FirstLoans s base first true) :
    Discv5.EntrySet.RISCV64.input p first =
      ⟨EthLib.Networking.Enr.KEY_IP6.data.toList,(ipBytes p s 16).toArray.toList⟩ := by
  have key := literal_bytes entry frame (datum := expectedIP6) (by simp [literalBindings])
  have value := first_ip_bytes entry frame 16 (by decide)
  simp only [FirstLoans,ite_true] at loans
  simp [Discv5.EntrySet.RISCV64.input,loans.1,loans.2,literalRegion,expectedIP6,
    EthLib.Networking.Enr.KEY_IP6] at key ⊢
  exact ⟨key,value⟩

theorem second_input4 {p : Placement} {s second storeInput : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s second) (nonzero : port p s ≠ 0#64)
    (key : second.regs.get? .x11 = some (base - 3064#64)) (keyLength : second.regs.get? .x12 = some 3)
    (value : second.regs.get? .x13 = some ((localStack s).base + 112#64))
    (width : second.regs.get? .x14 = some (portWidth p s))
    (pointer : storeInput.regs.get? .x10 = some ((localStack s).base + 112#64))
    (storeValue : storeInput.regs.get? .x11 = some (port p s))
    (storeLength : storeInput.regs.get? .x12 = some (portWidth p s))
    (bytes : ∀ i : Fin (Discv5.StoreBE.RISCV64.output storeInput).size,
      (view p second).byteAt (Discv5.StoreBE.RISCV64.pointer storeInput + BitVec.ofNat 64 i.val) =
        (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue storeInput)
          (Discv5.StoreBE.RISCV64.output storeInput).size)[i.val]'(by simp [i.isLt])) :
    Discv5.EntrySet.RISCV64.input p second =
      ⟨EthLib.Networking.Enr.KEY_UDP.data.toList,Discv5.SetEndpoint.abiPortBytes (port p s)⟩ := by
  have k := second_input_key entry frame key keyLength
  have v := second_input_value nonzero value width pointer storeValue storeLength bytes
  cases h : Discv5.EntrySet.RISCV64.input p second with
  | mk a b => simp_all

theorem second_input6 {p : Placement} {s second storeInput : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s second) (nonzero : port p s ≠ 0#64)
    (key : second.regs.get? .x11 = some (base - 3056#64)) (keyLength : second.regs.get? .x12 = some 4)
    (value : second.regs.get? .x13 = some ((localStack s).base + 112#64))
    (width : second.regs.get? .x14 = some (portWidth p s))
    (pointer : storeInput.regs.get? .x10 = some ((localStack s).base + 112#64))
    (storeValue : storeInput.regs.get? .x11 = some (port p s))
    (storeLength : storeInput.regs.get? .x12 = some (portWidth p s))
    (bytes : ∀ i : Fin (Discv5.StoreBE.RISCV64.output storeInput).size,
      (view p second).byteAt (Discv5.StoreBE.RISCV64.pointer storeInput + BitVec.ofNat 64 i.val) =
        (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue storeInput)
          (Discv5.StoreBE.RISCV64.output storeInput).size)[i.val]'(by simp [i.isLt])) :
    Discv5.EntrySet.RISCV64.input p second =
      ⟨EthLib.Networking.Enr.KEY_UDP6.data.toList,Discv5.SetEndpoint.abiPortBytes (port p s)⟩ := by
  have k := second6_input_key entry frame key keyLength
  have v := second_input_value nonzero value width pointer storeValue storeLength bytes
  cases h : Discv5.EntrySet.RISCV64.input p second with
  | mk a b => simp_all

end Discv5.SetEndpoint.RISCV64
