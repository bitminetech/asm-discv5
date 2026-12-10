import Proofs.Discv5SetEndpointRISCV64IPv6

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.EntrySet (keyCapacity valueCapacity)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem child_ipv6_key {base : Address} {u : Machine}
    (key : u.regs.get? .x11 = some (base - 3060#64)) (size : u.regs.get? .x12 = some 3) :
    Discv5.EntrySet.RISCV64.keyLoan u = literalRegion base expectedIP6 := by
  simp only [Discv5.EntrySet.RISCV64.keyLoan,key,size,Option.getD_some,
    literalRegion,expectedIP6]
  rw [BitVec.sub_eq_add_neg]
  rfl


theorem child_ipv6_value {s u : Machine}
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64))
    (size : u.regs.get? .x14 = some 16) :
    Discv5.EntrySet.RISCV64.valueLoan u = ⟨endpointAddress s + 16#64,16⟩ := by
  simp [Discv5.EntrySet.RISCV64.valueLoan,value,size]


theorem child_ipv6_value_inside {p : Placement} {s : Machine} {base a : Address}
    (entry : Entry p s base) (inside : (Region.mk (endpointAddress s + 16#64) 16).Contains a) :
    (endpointRegion s).Contains a := by
  have valid := endpoint_valid entry
  change (endpointAddress s).toNat + 32 ≤ 2^64 at valid
  change (endpointAddress s + 16#64).toNat ≤ a.toNat ∧
    a.toNat < (endpointAddress s + 16#64).toNat + 16 at inside
  change (endpointAddress s).toNat ≤ a.toNat ∧ a.toNat < (endpointAddress s).toNat + 32
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (endpointAddress s).toNat + 16 < 2^64)] at inside
  omega


theorem child_ipv6_read_inside {p : Placement} {s u : Machine} {base a : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3060#64)) (keySize : u.regs.get? .x12 = some 3)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 16)
    (readable : Discv5.EntrySet.RISCV64.Readable u a) : Readable s base a := by
  obtain ⟨r,member,inside⟩ := readable
  simp only [Discv5.EntrySet.RISCV64.readRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨stack s,by simp [readRegions],child_stack_inside sp inside⟩
  · exact ⟨table s,by simp [readRegions],by simpa [child_table_eq state] using inside⟩
  · exact ⟨literalRegion base expectedIP6,by simp [readRegions,literals,literalBindings],by simpa [child_ipv6_key key keySize] using inside⟩
  · exact ⟨endpointRegion s,by simp [readRegions],child_ipv6_value_inside entry (by simpa [child_ipv6_value value valueSize] using inside)⟩


theorem ipv6_child_boundary {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u)
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3060#64)) (keySize : u.regs.get? .x12 = some 3)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 16) :
    Discv5.EntrySet.RISCV64.Boundary p u (entrySetPC base) :=
  child_boundary entry frame (fun _ => child_text_inside)
    (fun _ => child_ipv6_read_inside entry sp state key keySize value valueSize)
    (fun _ => child_write_inside sp state)


theorem child_ipv6_return {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (resumePC base 106).toNat % 2 = 0 ∧ p.executable (resumePC base 106) ∧
      ¬Discv5.EntrySet.RISCV64.Text (entrySetPC base) (resumePC base 106) := by
  have valid := entry.textValid (callerCode base) (by simp [codeRegions])
  change base.toNat + 204 ≤ 2^64 at valid
  have atNat : (resumePC base 106).toNat = base.toNat + 110 := by
    simp only [resumePC,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base.toNat + 110 < 2^64)]
  have inside : Text base (resumePC base 106) := by
    refine ⟨callerCode base,by simp [codeRegions],?_⟩
    change base.toNat ≤ (resumePC base 106).toNat ∧ (resumePC base 106).toNat < base.toNat + 204
    rw [atNat]
    omega
  refine ⟨?_,(entry.platform.execGrant _ inside).1,?_⟩
  · rw [atNat]; have aligned := entry.alignment; omega
  · intro text
    obtain ⟨r,member,contains⟩ := text
    simp only [Discv5.EntrySet.RISCV64.text,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · change (entrySetPC base).toNat ≤ (resumePC base 106).toNat ∧
        (resumePC base 106).toNat < (entrySetPC base).toNat + 256 at contains
      rw [entry_pc_nat entry,atNat] at contains
      have low := entry.below
      omega
    · change (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)).toNat ≤ (resumePC base 106).toNat ∧
        (resumePC base 106).toNat < (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)).toNat + Discv5.Copy.Image.riscv64.length at contains
      rw [copy_pc_nat entry,atNat] at contains
      have len : Discv5.Copy.Image.riscv64.length = 20 := by decide +kernel
      rw [len] at contains
      have low := entry.below
      omega


theorem child_ipv6_value_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (⟨endpointAddress s + 16#64,16⟩ : Region).Valid := by
  have valid := endpoint_valid entry
  change (endpointAddress s).toNat + 32 ≤ 2^64 at valid
  change (endpointAddress s + 16#64).toNat + 16 ≤ 2^64
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (endpointAddress s).toNat + 16 < 2^64)]
  omega


theorem child_ipv6_read_valid {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3060#64)) (keySize : u.regs.get? .x12 = some 3)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 16) :
    ∀ r ∈ Discv5.EntrySet.RISCV64.readRegions u, r.Valid := by
  intro r member
  simp only [Discv5.EntrySet.RISCV64.readRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (child_stack_geometry entry sp).2.2
  · rw [child_table_eq state]
    exact entry.readValid (table s) (by simp [readRegions])
  · rw [child_ipv6_key key keySize]
    exact entry.readValid (literalRegion base expectedIP6) (by simp [readRegions,literals,literalBindings])
  · rw [child_ipv6_value value valueSize]
    exact child_ipv6_value_valid entry


theorem child_ipv6_stack_apart {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3060#64)) (keySize : u.regs.get? .x12 = some 3)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 16) :
    ∀ r ∈ [Discv5.EntrySet.RISCV64.table u,Discv5.EntrySet.RISCV64.keyLoan u,
      Discv5.EntrySet.RISCV64.valueLoan u,Discv5.EntrySet.RISCV64.callerCode (entrySetPC base),
      Discv5.EntrySet.RISCV64.copyCode (entrySetPC base)], (Discv5.EntrySet.RISCV64.stack u).Disjoint r := by
  intro r member a stackInside other
  have own := child_stack_inside sp stackInside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact entry.stackApart (table s) (by simp) a own (by simpa [child_table_eq state] using other)
  · exact entry.stackApart (literalRegion base expectedIP6) (by simp [literals,literalBindings]) a own
      (by simpa [child_ipv6_key key keySize] using other)
  · exact entry.stackApart (endpointRegion s) (by simp) a own
      (child_ipv6_value_inside entry (by simpa [child_ipv6_value value valueSize] using other))
  · exact entry.stackApart (entryCode base) (by simp [codeRegions]) a own (by simpa [entryCode,Discv5.EntrySet.RISCV64.callerCode] using other)
  · exact entry.stackApart (copyCode base) (by simp [codeRegions]) a own (by simpa [copyCode,Discv5.EntrySet.RISCV64.copyCode] using other)


theorem child_ipv6_table_apart {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3060#64)) (keySize : u.regs.get? .x12 = some 3)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 16) :
    ∀ r ∈ [Discv5.EntrySet.RISCV64.keyLoan u,Discv5.EntrySet.RISCV64.valueLoan u,
      Discv5.EntrySet.RISCV64.callerCode (entrySetPC base),Discv5.EntrySet.RISCV64.copyCode (entrySetPC base)],
      (Discv5.EntrySet.RISCV64.table u).Disjoint r := by
  intro r member a tableInside other
  have own : (table s).Contains a := by simpa [child_table_eq state] using tableInside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact entry.tableApart (literalRegion base expectedIP6) (by simp [literals,literalBindings]) a own
      (by simpa [child_ipv6_key key keySize] using other)
  · exact entry.tableApart (endpointRegion s) (by simp) a own
      (child_ipv6_value_inside entry (by simpa [child_ipv6_value value valueSize] using other))
  · exact entry.tableApart (entryCode base) (by simp [codeRegions]) a own (by simpa [entryCode,Discv5.EntrySet.RISCV64.callerCode] using other)
  · exact entry.tableApart (copyCode base) (by simp [codeRegions]) a own (by simpa [copyCode,Discv5.EntrySet.RISCV64.copyCode] using other)


theorem child_ipv6_entry {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u) (saved : SavedPresent u)
    (pc : u.regs.get? .PC = some (entrySetPC base))
    (ret : u.regs.get? .x1 = some (resumePC base 106))
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3060#64)) (keySize : u.regs.get? .x12 = some 3)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 16)
    (memory : u.mem = (spillMemory p s 13).mem) :
    Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) := by
  have olds := child_old_entries entry state memory
  have alignment := child_text_alignment entry
  have stackGeo := child_stack_geometry entry sp
  have returnGeo := child_ipv6_return entry
  have keyLoan := child_ipv6_key key keySize
  have valueLoan := child_ipv6_value value valueSize
  have linkEq : Discv5.LogDistance.RISCV64.link u = resumePC base 106 := by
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
    readValid := child_ipv6_read_valid entry sp state key keySize value valueSize
    stackApart := child_ipv6_stack_apart entry sp state key keySize value valueSize
    tableApart := child_ipv6_table_apart entry state key keySize value valueSize
    saved := saved
    linkReg := ?_
    linkAligned := ?_
    linkExecutable := ?_
    linkOutside := ?_
    platform := ipv6_child_boundary entry frame sp state key keySize value valueSize }
  · simpa [child_state_eq state] using state
  · simpa [keyLoan,literalRegion,expectedIP6,BitVec.sub_eq_add_neg] using key
  · simpa [keyLoan,literalRegion,expectedIP6] using keySize
  · simpa [valueLoan] using value
  · simpa [valueLoan] using valueSize
  · simp [Discv5.EntrySet.RISCV64.stackPointer,sp]
  · simpa [child_state_eq state] using entry.stateValid
  · simpa [child_state_eq state] using entry.stateAligned
  · simp [keyLoan,literalRegion,expectedIP6,keyCapacity]
  · simp [valueLoan,valueCapacity]
  · simpa [child_count_eq entry state memory] using entry.countBound
  · rw [olds]; exact entry.slotsValid
  · rw [olds]; exact entry.sorted
  · simpa [linkEq] using ret
  · simpa [linkEq] using returnGeo.1
  · simpa [linkEq] using returnGeo.2.1
  · simpa [linkEq] using returnGeo.2.2


theorem ipv6_first_child {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u) (saved : SavedPresent u)
    (pc : u.regs.get? .PC = some (entrySetPC base))
    (ret : u.regs.get? .x1 = some (resumePC base 106))
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3060#64)) (keySize : u.regs.get? .x12 = some 3)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 16)
    (memory : u.mem = (spillMemory p s 13).mem) :
    ∃ t trace, Replay p base (link s) u (trace.map Event.entrySet) t ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t trace ∧
      Discv5.EntrySet.RISCV64.Result p u t ∧
      t.regs.get? .PC = some (resumePC base 106) ∧ t.regs.get? .x2 = u.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr u i) ∧
      trace.length ≤ 14504 := by
  have ready := child_ipv6_entry entry frame saved pc ret sp state key keySize value valueSize memory
  obtain ⟨t,trace,done,bound,_⟩ := _root_.RISCV64.discv5_entry_set.equal.termination p u (entrySetPC base) ready
  have abi := _root_.RISCV64.discv5_entry_set.equal.abi p u (entrySetPC base) t trace ready done
  have result := _root_.RISCV64.discv5_entry_set.equal.reference.1 p u (entrySetPC base) t trace ready done
  have linkEq : link u = resumePC base 106 := by simp [link,ret]
  have returned : t.regs.get? .PC = some (resumePC base 106) := by simpa [linkEq] using abi.1
  have inside : entrySetPC base ≠ link s := by
    intro same
    apply entry.linkOutside
    refine ⟨entryCode base,by simp [codeRegions],?_⟩
    rw [← same]
    change (entrySetPC base).toNat ≤ (entrySetPC base).toNat ∧
      (entrySetPC base).toNat < (entrySetPC base).toNat + 256
    omega
  refine ⟨t,trace,?_,done,result,returned,abi.2.1,abi.2.2,bound⟩
  simpa using (Replay.entrySet 106 (by decide) pc inside ret ready done returned (Replay.done t))


theorem ipv6_after_first_call {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u t pretrace child, Replay p base (link s) s (pretrace ++ child.map Event.entrySet) t ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t child ∧
      Discv5.EntrySet.RISCV64.Result p u t ∧ Cursor p s base 41 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ child.length ≤ 14504 := by
  obtain ⟨pretrace,u,path,frame,present,pc,ret,r9,r18,r22,state,key,keySize,value,valueSize,sp,memory⟩ :=
    ipv6_enters_entry_set entry family6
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
  exact ⟨u,t,pretrace,child,path.append childPath,frame,⟨child_ipv6_key key keySize,child_ipv6_value value valueSize⟩,memory,state,ready,done,result,⟨frame',pc',stack'⟩,present',r9',r18',r22',bound⟩

end Discv5.SetEndpoint.RISCV64
