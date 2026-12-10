import Proofs.Discv5SetEndpointX86_64SavedFrame
import Proofs.Discv5SetEndpointABI

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000

theorem StackFrame.returnWord {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) : m.readSize .q s.regs.rsp = continuation s := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply frame
  intro overlap
  exact entry.stackApart (returnSlot s) (by simp) _ overlap (return_byte_parent entry hi)

/-- The first update may change the table, but cannot alter a linked key literal. -/
theorem PostFrame.literal {g : Grants} {s : Cpu} {m : Mem} (frame : PostFrame s m)
    (entry : Entry g s) : ∀ datum ∈ literalBindings, ∀ i < datum.2.length,
      m.read ((literalRegion s.rip datum).base + BitVec.ofNat 64 i) = datum.2[i]!.toBitVec := by
  intro datum member i fit
  have region : literalRegion s.rip datum ∈ literals s := List.mem_map.mpr ⟨datum,member,rfl⟩
  have inside : (literalRegion s.rip datum).Contains ((literalRegion s.rip datum).base + BitVec.ofNat 64 i) :=
    Discv5.Bucket.X86_64.offset_in (entry.readValid _ (by simp [readRegions,region])) fit
  rw [frame _ (fun overlap => entry.stackApart _ (by simp [region]) _ overlap inside)
    (fun overlap => entry.tableApart _ (by simp [region]) _ overlap inside)]
  exact entry.constants datum member i fit

theorem PostFrame.endpoint {g : Grants} {s : Cpu} {m : Mem} (frame : PostFrame s m)
    (entry : Entry g s) : ∀ a, (endpointRegion s).Contains a → m.read a = s.mem.read a := by
  intro a inside
  exact frame a (fun overlap => entry.stackApart (endpointRegion s) (by simp) a overlap inside)
    (fun overlap => entry.tableApart (endpointRegion s) (by simp) a overlap inside)

theorem ip4_port_registers (initial s : Cpu) :
    (ip4PortSetup initial s).regs.rbx = s.regs.rbx ∧
    (ip4PortSetup initial s).regs.rbp = s.regs.rbp ∧
    (ip4PortSetup initial s).regs.rsp = s.regs.rsp ∧
    (ip4PortSetup initial s).regs.r12 = initial.rip-3720#64 ∧
    (ip4PortSetup initial s).regs.r13 = 3#64 ∧
    (ip4PortSetup initial s).regs.r15 = (s.regs.r15 ||| s.regs.rax) := by
  simp [ip4PortSetup,recordResult,movePC,Regs.set,Cpu.setRip]

theorem ip6_port_registers (initial s : Cpu) :
    (ip6PortSetup initial s).regs.rbx = s.regs.rbx ∧
    (ip6PortSetup initial s).regs.rbp = s.regs.rbp ∧
    (ip6PortSetup initial s).regs.rsp = s.regs.rsp ∧
    (ip6PortSetup initial s).regs.r12 = initial.rip-3712#64 ∧
    (ip6PortSetup initial s).regs.r13 = 4#64 ∧
    (ip6PortSetup initial s).regs.r15 = (s.regs.r15 ||| s.regs.rax) := by
  simp [ip6PortSetup,recordResult,movePC,Regs.set]

theorem ip4_port_memory (initial s : Cpu) : (ip4PortSetup initial s).mem = s.mem := by
  rfl

theorem ip6_port_memory (initial s : Cpu) : (ip6PortSetup initial s).mem = s.mem := by
  rfl

theorem PostFrame.secondLinked {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : PostFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp-72#64) :
    PostFrame initial (linked (secondSetup initial s) initial.rip 49
      (entrySetTarget initial.rip)).mem := by
  let v := secondSetup initial s
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 :=
    (second_setup_registers initial s).2.2.2.2.2.trans sp
  intro a noStack noTable
  change (v.mem.writeN (v.regs.rsp-8#64) (sitePC initial.rip 49+5#64) 8).read a = initial.mem.read a
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact frame a noStack noTable
  · intro i hi same
    exact noStack (same.symm ▸ call_slot_in_stack entry vsp i hi)

/-- The port encoder writes only its private stack slice. -/
theorem store_preserves_postFrame {g : Grants} {initial s t : Cpu}
    {child : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8)
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child) :
    PostFrame initial t.mem := by
  let v := storeSetup initial s
  let u := linked v initial.rip 43 (storeBETarget initial.rip)
  have ready := linked_store_ready entry cursor frame sp width
  have safe := _root_.X86_64.discv5_store_be.equal.memorySafety (storeBETarget initial.rip) u t child ready native
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (store_setup_registers initial s).2.2.2.trans sp
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,vsp]
    bv_decide
  have ptr : u.regs.rdi = initial.regs.rsp-72#64 := by simp [u,linked,v,storeSetup,movePC,Regs.set,sp]
  have uw : u.regs.rdx.toNat ≤ 8 := by simpa [u,linked,v,storeSetup,movePC,Regs.set] using width
  intro a noStack noTable
  have noOut : ¬(Discv5.StoreBE.X86_64.output u).Contains a := by
    intro inside
    rw [store_output_piece usp ptr] at inside
    have parent := Discv5.EntrySet.X86_64.piece_subset (entry.readValid (stack initial) (by simp [readRegions]))
      (off:=88) (n:=u.regs.rdx.toNat) (by change 88+u.regs.rdx.toNat ≤ 160; omega)
      (by change 88 < 160; decide) inside
    exact noStack parent
  rw [safe.2.2.2 a noOut]
  change (v.mem.writeN (v.regs.rsp-8#64) (sitePC initial.rip 43+5#64) 8).read a = initial.mem.read a
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact frame a noStack noTable
  · intro i hi same
    exact noStack (same.symm ▸ call_slot_in_stack entry vsp i hi)

theorem store_preserves_registers {g : Grants} {initial s t : Cpu}
    {child : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8)
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child) :
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
    t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧ t.flags.df = s.flags.df := by
  let u := linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)
  have ready := linked_store_ready entry cursor frame sp width
  have abi := _root_.X86_64.discv5_store_be.equal.abi (storeBETarget initial.rip) u t child ready native
  have bx := congrArg (fun r : Regs => r.rbx) abi.1
  have bp := congrArg (fun r : Regs => r.rbp) abi.1
  have r12 := congrArg (fun r : Regs => r.r12) abi.1
  have r13 := congrArg (fun r : Regs => r.r13) abi.1
  have r14 := congrArg (fun r : Regs => r.r14) abi.1
  have r15 := congrArg (fun r : Regs => r.r15) abi.1
  simp [Discv5.StoreBE.X86_64.keptRegs,u,linked,storeSetup,movePC,Regs.set] at bx bp r12 r13 r14 r15
  have df := abi.2.1
  simp [Discv5.StoreBE.X86_64.keptExtras,u,linked,storeSetup,movePC,Regs.set] at df
  exact ⟨bx,bp,r12,r13,r14,r15,df.2.2.2.2.2.1⟩

theorem udp_key_bytes {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : PostFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (key : s.regs.r12 = initial.rip-3720#64) (keyLen : s.regs.r13 = 3#64) :
    (Discv5.EntrySet.X86_64.input (linked (secondSetup initial s) initial.rip 49
      (entrySetTarget initial.rip))).key = [0x75,0x64,0x70] := by
  have uf := frame.secondLinked entry sp
  have c0 := uf.literal entry expectedUDP (by simp [literalBindings]) 0 (by decide)
  have c1 := uf.literal entry expectedUDP (by simp [literalBindings]) 1 (by decide)
  have c2 := uf.literal entry expectedUDP (by simp [literalBindings]) 2 (by decide)
  simp [linked,secondSetup,movePC,Regs.set,Discv5.EntrySet.X86_64.input,
    Discv5.EntrySet.X86_64.keyLoan,Discv5.EntrySet.X86_64.keyLength,
    Discv5.EntrySet.X86_64.byteList,expectedUDP,literalRegion,key,keyLen] at c0 c1 c2 ⊢
  have address : initial.rip - 3720#64 = initial.rip + 18446744073709547896#64 := by bv_decide
  simp [List.range_succ,address,c0,c1,c2]

theorem udp6_key_bytes {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : PostFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (key : s.regs.r12 = initial.rip-3712#64) (keyLen : s.regs.r13 = 4#64) :
    (Discv5.EntrySet.X86_64.input (linked (secondSetup initial s) initial.rip 49
      (entrySetTarget initial.rip))).key = [0x75,0x64,0x70,0x36] := by
  have uf := frame.secondLinked entry sp
  have c0 := uf.literal entry expectedUDP6 (by simp [literalBindings]) 0 (by decide)
  have c1 := uf.literal entry expectedUDP6 (by simp [literalBindings]) 1 (by decide)
  have c2 := uf.literal entry expectedUDP6 (by simp [literalBindings]) 2 (by decide)
  have c3 := uf.literal entry expectedUDP6 (by simp [literalBindings]) 3 (by decide)
  simp [linked,secondSetup,movePC,Regs.set,Discv5.EntrySet.X86_64.input,
    Discv5.EntrySet.X86_64.keyLoan,Discv5.EntrySet.X86_64.keyLength,
    Discv5.EntrySet.X86_64.byteList,expectedUDP6,literalRegion,key,keyLen] at c0 c1 c2 c3 ⊢
  have address : initial.rip - 3712#64 = initial.rip + 18446744073709547904#64 := by bv_decide
  simp [List.range_succ,address,c0,c1,c2,c3]

/-- The entry-set byte view and the store-be byte view read the same memory. -/
theorem byteList_store_view (m : Mem) (r : Region) :
    Discv5.EntrySet.X86_64.byteList m r.base r.size =
      (Discv5.StoreBE.X86_64.outputBytes m r).map UInt8.ofBitVec := by
  simp [Discv5.EntrySet.X86_64.byteList,Discv5.StoreBE.X86_64.outputBytes,List.map_map]

theorem child_return_port_apart {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {n : Nat} :
    (Discv5.EntrySet.X86_64.returnSlot u).Disjoint (portValue s n) := by
  rw [child_return_eq sp]
  intro a left right
  have valid := entry.readValid (stack s) (by simp [readRegions])
  change (stack s).base.toNat+160 ≤ 2^64 at valid
  change ((stack s).base+80#64).toNat ≤ a.toNat ∧ a.toNat < ((stack s).base+80#64).toNat+8 at left
  change ((stack s).base+88#64).toNat ≤ a.toNat ∧ a.toNat < ((stack s).base+88#64).toNat+n at right
  rw [BitVec.toNat_add] at left right
  have small80 : (stack s).base.toNat+(80#64).toNat < 2^64 := by simp; omega
  have small88 : (stack s).base.toNat+(88#64).toNat < 2^64 := by simp; omega
  rw [Nat.mod_eq_of_lt small80] at left
  rw [Nat.mod_eq_of_lt small88] at right
  simp only [BitVec.toNat_ofNat] at left right
  omega

theorem second_linked_port_same {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) {n : Nat} :
    ∀ a, (portValue initial n).Contains a →
      (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)).mem.read a = s.mem.read a := by
  let v := secondSetup initial s
  let u := linked v initial.rip 49 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (second_setup_registers initial s).2.2.2.2.2.trans sp
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,vsp]
    bv_decide
  intro a portHit
  change (v.mem.writeN (v.regs.rsp-8#64) (sitePC initial.rip 49+5#64) 8).read a = s.mem.read a
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · rfl
  · intro i hi same
    have slot : (Discv5.EntrySet.X86_64.returnSlot u).Contains (v.regs.rsp-8#64+BitVec.ofNat 64 i) := by
      have valid := child_return_valid entry usp
      exact Discv5.Bucket.X86_64.offset_in valid hi
    exact child_return_port_apart entry usp a (same.symm ▸ slot) portHit

theorem second_value_same {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (state : s.regs.rbx = initial.regs.rdi)
    {datum : Int × List UInt8} (key : s.regs.r12 = (literalRegion initial.rip datum).base)
    (keyLen : s.regs.r13.toNat = datum.2.length) (width : s.regs.r14.toNat ≤ 8) :
    (Discv5.EntrySet.X86_64.input (linked (secondSetup initial s) initial.rip 49
      (entrySetTarget initial.rip))).value =
      Discv5.EntrySet.X86_64.byteList s.mem (portValue initial s.regs.r14.toNat).base s.regs.r14.toNat := by
  let u := linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)
  have regions := second_linked_regions initial s state sp key keyLen
  change Discv5.EntrySet.X86_64.byteList u.mem (Discv5.EntrySet.X86_64.valueLoan u).base
    (Discv5.EntrySet.X86_64.valueLoan u).size = _
  rw [regions.2.2]
  unfold Discv5.EntrySet.X86_64.byteList
  apply List.map_congr_left
  intro i member
  apply congrArg UInt8.ofBitVec
  apply second_linked_port_same entry sp
  apply Discv5.Bucket.X86_64.offset_in (port_value_valid entry width)
  exact List.mem_range.mp member

theorem ip4_key_bytes {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : StackFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp-72#64) :
    (Discv5.EntrySet.X86_64.input (linked (ip4Setup initial s) initial.rip 18
      (entrySetTarget initial.rip))).key = [0x69,0x70] := by
  let v := ip4Setup initial s
  let u := linked v initial.rip 18 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip4_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip4Setup,movePC] using frame
  have uf : StackFrame initial u.mem := StackFrame.linked entry vf vsp 18 (entrySetTarget initial.rip)
  have c0 := uf.literal entry expectedIP (by simp [literalBindings]) 0 (by decide)
  have c1 := uf.literal entry expectedIP (by simp [literalBindings]) 1 (by decide)
  simp [u,linked,v,ip4Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.input,
    Discv5.EntrySet.X86_64.keyLoan,Discv5.EntrySet.X86_64.keyLength,
    Discv5.EntrySet.X86_64.byteList,expectedIP,literalRegion] at c0 c1 ⊢
  have address : initial.rip - 3724#64 = initial.rip + 18446744073709547892#64 := by bv_decide
  simp [List.range_succ,address,c0,c1]

theorem ip6_key_bytes {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : StackFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp-72#64) :
    (Discv5.EntrySet.X86_64.input (linked (ip6Setup initial s) initial.rip 30
      (entrySetTarget initial.rip))).key = [0x69,0x70,0x36] := by
  let v := ip6Setup initial s
  let u := linked v initial.rip 30 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip6_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip6Setup,movePC] using frame
  have uf : StackFrame initial u.mem := StackFrame.linked entry vf vsp 30 (entrySetTarget initial.rip)
  have c0 := uf.literal entry expectedIP6 (by simp [literalBindings]) 0 (by decide)
  have c1 := uf.literal entry expectedIP6 (by simp [literalBindings]) 1 (by decide)
  have c2 := uf.literal entry expectedIP6 (by simp [literalBindings]) 2 (by decide)
  simp [u,linked,v,ip6Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.input,
    Discv5.EntrySet.X86_64.keyLoan,Discv5.EntrySet.X86_64.keyLength,
    Discv5.EntrySet.X86_64.byteList,expectedIP6,literalRegion] at c0 c1 c2 ⊢
  have address : initial.rip - 3716#64 = initial.rip + 18446744073709547900#64 := by bv_decide
  simp [List.range_succ,address,c0,c1,c2]

/-- Reading the IP payload after the call instruction yields the original endpoint bytes. -/
theorem endpoint_bytes_stable {g : Grants} {initial : Cpu} {m : Mem}
    (entry : Entry g initial) (frame : StackFrame initial m) {n : Nat} (fits : n ≤ 16) :
    Discv5.EntrySet.X86_64.byteList m ((endpointRegion initial).base+16#64) n =
      Discv5.EntrySet.X86_64.byteList initial.mem ((endpointRegion initial).base+16#64) n := by
  unfold Discv5.EntrySet.X86_64.byteList
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  apply congrArg UInt8.ofBitVec
  apply frame.endpoint entry
  rw [BitVec.add_assoc,show 16#64 = BitVec.ofNat 64 16 from rfl,← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid (endpointRegion initial) (by simp [readRegions]))
    (by change 16+i < 32; omega)

theorem ip_bytes_view (initial : Cpu) (n : Nat) :
    Discv5.EntrySet.X86_64.byteList initial.mem ((endpointRegion initial).base+16#64) n =
      (ipBytes initial n).toArray.toList := by
  apply List.ext_getElem
  · simp [Discv5.EntrySet.X86_64.byteList]
  · intro i left right
    simp [Discv5.EntrySet.X86_64.byteList,ipBytes]

theorem ip4_value_bytes {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : StackFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : s.regs.rbp = (endpointRegion initial).base) :
    (Discv5.EntrySet.X86_64.input (linked (ip4Setup initial s) initial.rip 18
      (entrySetTarget initial.rip))).value = (ipBytes initial 4).toArray.toList := by
  let v := ip4Setup initial s
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip4_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip4Setup,movePC] using frame
  have uf := StackFrame.linked entry vf vsp 18 (entrySetTarget initial.rip)
  have same := (endpoint_bytes_stable entry uf (n:=4) (by decide)).trans (ip_bytes_view initial 4)
  simpa [v,linked,ip4Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.input,
    Discv5.EntrySet.X86_64.valueLoan,Discv5.EntrySet.X86_64.valueLength,endpoint] using same

theorem ip6_value_bytes {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : StackFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : s.regs.rbp = (endpointRegion initial).base) :
    (Discv5.EntrySet.X86_64.input (linked (ip6Setup initial s) initial.rip 30
      (entrySetTarget initial.rip))).value = (ipBytes initial 16).toArray.toList := by
  let v := ip6Setup initial s
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip6_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip6Setup,movePC] using frame
  have uf := StackFrame.linked entry vf vsp 30 (entrySetTarget initial.rip)
  have same := (endpoint_bytes_stable entry uf (n:=16) (by decide)).trans (ip_bytes_view initial 16)
  simpa [v,linked,ip6Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.input,
    Discv5.EntrySet.X86_64.valueLoan,Discv5.EntrySet.X86_64.valueLength,endpoint] using same

def addressRow (s : Cpu) (v6 : Bool) : Discv5.EntrySet.Entry :=
  if v6 then ⟨[0x69,0x70,0x36], (ipBytes s 16).toArray.toList⟩
  else ⟨[0x69,0x70], (ipBytes s 4).toArray.toList⟩

theorem ip4_input_row {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : StackFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : s.regs.rbp = (endpointRegion initial).base) :
    Discv5.EntrySet.X86_64.input (linked (ip4Setup initial s) initial.rip 18
      (entrySetTarget initial.rip)) = addressRow initial false := by
  have key := ip4_key_bytes entry frame sp
  have value := ip4_value_bytes entry frame sp endpoint
  cases h : Discv5.EntrySet.X86_64.input (linked (ip4Setup initial s) initial.rip 18
      (entrySetTarget initial.rip)) with
  | mk k v => simp_all [addressRow]

theorem ip6_input_row {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : StackFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : s.regs.rbp = (endpointRegion initial).base) :
    Discv5.EntrySet.X86_64.input (linked (ip6Setup initial s) initial.rip 30
      (entrySetTarget initial.rip)) = addressRow initial true := by
  have key := ip6_key_bytes entry frame sp
  have value := ip6_value_bytes entry frame sp endpoint
  cases h : Discv5.EntrySet.X86_64.input (linked (ip6Setup initial s) initial.rip 30
      (entrySetTarget initial.rip)) with
  | mk k v => simp_all [addressRow]

def portRow (s : Cpu) (v6 : Bool) : Discv5.EntrySet.Entry :=
  if v6 then ⟨EthLib.Networking.Enr.KEY_UDP6.data.toList, abiPortBytes (port s)⟩
  else ⟨EthLib.Networking.Enr.KEY_UDP.data.toList, abiPortBytes (port s)⟩

theorem requested_ipv4 (s : Cpu) (family4 : family s = 4#64) :
    requestedEntries s = [addressRow s false] ++
      (if port s = 0#64 then [] else [portRow s false]) := by
  simp [requestedEntries,family4,abiIPv4Entries,ipv4_entries,addressRow,portRow,
    EthLib.Networking.Enr.KEY_IP]

theorem requested_ipv6 (s : Cpu) (family6 : family s = 6#64) :
    requestedEntries s = [addressRow s true] ++
      (if port s = 0#64 then [] else [portRow s true]) := by
  simp [requestedEntries,family6,abiIPv6Entries,ipv6_entries,addressRow,portRow,
    EthLib.Networking.Enr.KEY_IP6]

/-- The machine's width choice implements the full-u64 port adapter. -/
theorem port_width_store (value : Address) (nonzero : value ≠ 0#64) :
    Discv5.StoreBE.ethlibEncode value (portWidth value).toNat =
      (Discv5.SetEndpoint.abiPortBytes value).map UInt8.toBitVec := by
  have widths : (portWidth value).toNat = Discv5.SetEndpoint.portWidth value.toNat := by
    by_cases short : value.toNat < 256 <;> simp [portWidth,Discv5.SetEndpoint.portWidth,short]
  rw [Discv5.StoreBE.ethlibEncode_eq_encode,widths, ← Discv5.SetEndpoint.abi_port_store value nonzero]

theorem encoded_port_as_entry_value (m : Mem) (r : Region) (value : Address)
    (nonzero : value ≠ 0#64)
    (bytes : Discv5.StoreBE.X86_64.outputBytes m r =
      Discv5.StoreBE.ethlibEncode value (portWidth value).toNat) :
    Discv5.EntrySet.X86_64.byteList m r.base r.size = Discv5.SetEndpoint.abiPortBytes value := by
  rw [byteList_store_view,bytes,port_width_store value nonzero]
  simp [List.map_map,Function.comp_def]

theorem second_value_encoded {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (state : s.regs.rbx = initial.regs.rdi)
    {datum : Int × List UInt8} (key : s.regs.r12 = (literalRegion initial.rip datum).base)
    (keyLen : s.regs.r13.toNat = datum.2.length) (width : s.regs.r14.toNat ≤ 8)
    (nonzero : port initial ≠ 0#64)
    (bytes : Discv5.StoreBE.X86_64.outputBytes s.mem (portValue initial s.regs.r14.toNat) =
      Discv5.StoreBE.ethlibEncode (port initial) (portWidth (port initial)).toNat) :
    (Discv5.EntrySet.X86_64.input (linked (secondSetup initial s) initial.rip 49
      (entrySetTarget initial.rip))).value = abiPortBytes (port initial) := by
  rw [second_value_same entry sp state key keyLen width]
  exact encoded_port_as_entry_value s.mem _ (port initial) nonzero bytes

theorem store_actual_port_bytes {g : Grants} {initial s t : Cpu}
    {child : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8)
    (value : s.regs.rsi = port initial) (selected : s.regs.r14 = portWidth (port initial))
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child) :
    Discv5.StoreBE.X86_64.outputBytes t.mem (portValue initial (portWidth (port initial)).toNat) =
      Discv5.StoreBE.ethlibEncode (port initial) (portWidth (port initial)).toNat := by
  let v := storeSetup initial s
  let u := linked v initial.rip 43 (storeBETarget initial.rip)
  have ready := linked_store_ready entry cursor frame sp width
  have result := _root_.X86_64.discv5_store_be.equal.reference (storeBETarget initial.rip) u t child ready native
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (store_setup_registers initial s).2.2.2.trans sp
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,vsp]
    bv_decide
  have ptr : u.regs.rdi = initial.regs.rsp-72#64 := by simp [u,linked,v,storeSetup,movePC,Regs.set,sp]
  rw [store_output_piece usp ptr] at result
  simpa [u,linked,v,storeSetup,movePC,Regs.set,value,selected] using result

/-- The actual encoder output is the value supplied to the next checked call. -/
theorem second_value_after_store {g : Grants} {initial s t : Cpu}
    {child : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8)
    (value : s.regs.rsi = port initial) (selected : s.regs.r14 = portWidth (port initial))
    (state : s.regs.rbx = initial.regs.rdi) {datum : Int × List UInt8}
    (key : s.regs.r12 = (literalRegion initial.rip datum).base)
    (keyLen : s.regs.r13.toNat = datum.2.length) (nonzero : port initial ≠ 0#64)
    (restored : t.regs.rsp = s.regs.rsp)
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child) :
    (Discv5.EntrySet.X86_64.input (linked (secondSetup initial t) initial.rip 49
      (entrySetTarget initial.rip))).value = abiPortBytes (port initial) := by
  obtain ⟨bx,_,r12,r13,r14,_,_⟩ := store_preserves_registers entry cursor frame sp width native
  have bytes := store_actual_port_bytes entry cursor frame sp width value selected native
  have tsp : t.regs.rsp = initial.regs.rsp-72#64 := restored.trans sp
  have tstate : t.regs.rbx = initial.regs.rdi := bx.trans state
  have tkey : t.regs.r12 = (literalRegion initial.rip datum).base := r12.trans key
  have tlen : t.regs.r13.toNat = datum.2.length := by rw [r13]; exact keyLen
  have twidth : t.regs.r14.toNat ≤ 8 := by rw [r14]; exact width
  have stored : Discv5.StoreBE.X86_64.outputBytes t.mem (portValue initial t.regs.r14.toNat) =
      Discv5.StoreBE.ethlibEncode (port initial) (portWidth (port initial)).toNat := by
    simpa [r14,selected] using bytes
  exact second_value_encoded entry tsp tstate tkey tlen twidth nonzero stored

theorem udp_row_after_store {g : Grants} {initial s t : Cpu}
    {child : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8)
    (value : s.regs.rsi = port initial) (selected : s.regs.r14 = portWidth (port initial))
    (state : s.regs.rbx = initial.regs.rdi) (key : s.regs.r12 = initial.rip-3720#64)
    (keyLen : s.regs.r13 = 3#64) (nonzero : port initial ≠ 0#64)
    (restored : t.regs.rsp = s.regs.rsp)
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child) :
    Discv5.EntrySet.X86_64.input (linked (secondSetup initial t) initial.rip 49
      (entrySetTarget initial.rip)) = portRow initial false := by
  obtain ⟨_,_,r12,r13,_,_,_⟩ := store_preserves_registers entry cursor frame sp width native
  have frame' := store_preserves_postFrame entry cursor frame sp width native
  have tsp : t.regs.rsp = initial.regs.rsp-72#64 := restored.trans sp
  have key' : t.regs.r12 = initial.rip-3720#64 := r12.trans key
  have len' : t.regs.r13 = 3#64 := r13.trans keyLen
  have actualKey := udp_key_bytes entry frame' tsp key' len'
  have keyRegion : s.regs.r12 = (literalRegion initial.rip expectedUDP).base := by
    rw [key]
    simp [literalRegion,expectedUDP]
    bv_decide
  have lenRegion : s.regs.r13.toNat = expectedUDP.2.length := by simp [keyLen,expectedUDP]
  have actualValue := second_value_after_store entry cursor frame sp width value selected state
    keyRegion lenRegion nonzero restored native
  cases h : Discv5.EntrySet.X86_64.input (linked (secondSetup initial t) initial.rip 49
      (entrySetTarget initial.rip)) with
  | mk k v => simp_all [portRow,EthLib.Networking.Enr.KEY_UDP]

theorem udp6_row_after_store {g : Grants} {initial s t : Cpu}
    {child : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8)
    (value : s.regs.rsi = port initial) (selected : s.regs.r14 = portWidth (port initial))
    (state : s.regs.rbx = initial.regs.rdi) (key : s.regs.r12 = initial.rip-3712#64)
    (keyLen : s.regs.r13 = 4#64) (nonzero : port initial ≠ 0#64)
    (restored : t.regs.rsp = s.regs.rsp)
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child) :
    Discv5.EntrySet.X86_64.input (linked (secondSetup initial t) initial.rip 49
      (entrySetTarget initial.rip)) = portRow initial true := by
  obtain ⟨_,_,r12,r13,_,_,_⟩ := store_preserves_registers entry cursor frame sp width native
  have frame' := store_preserves_postFrame entry cursor frame sp width native
  have tsp : t.regs.rsp = initial.regs.rsp-72#64 := restored.trans sp
  have key' : t.regs.r12 = initial.rip-3712#64 := r12.trans key
  have len' : t.regs.r13 = 4#64 := r13.trans keyLen
  have actualKey := udp6_key_bytes entry frame' tsp key' len'
  have keyRegion : s.regs.r12 = (literalRegion initial.rip expectedUDP6).base := by
    rw [key]
    simp [literalRegion,expectedUDP6]
    bv_decide
  have lenRegion : s.regs.r13.toNat = expectedUDP6.2.length := by simp [keyLen,expectedUDP6]
  have actualValue := second_value_after_store entry cursor frame sp width value selected state
    keyRegion lenRegion nonzero restored native
  cases h : Discv5.EntrySet.X86_64.input (linked (secondSetup initial t) initial.rip 49
      (entrySetTarget initial.rip)) with
  | mk k v => simp_all [portRow,EthLib.Networking.Enr.KEY_UDP6]

end Discv5.SetEndpoint.X86_64
