import Proofs.Discv5SetEndpointRISCV64Return

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
set_option maxRecDepth 4096

theorem finish_status {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 62 s)
    (status : Address) (known : s.regs.get? .x22 = some status)
    (intact : SpillIntact p initial s) :
    ∃ t trace, Replay p base (link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some status ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧ t.mem = s.mem := by
  obtain ⟨move,next⟩ := cursor.moveAt (j := (63 : SiteIndex)) entry .x10 .x22 status
    (by simpa [prepared,Gpr.read,read_put_other] using known) rfl rfl
  have pc : (writeAdvance base 62 s .x10 status (sitePC base 63)).regs.get? .PC = some (base + 174#64) := by
    simpa [sitePC,siteAt,sites] using next.pc
  have spill : SpillIntact p initial (writeAdvance base 62 s .x10 status (sitePC base 63)) :=
    spill_intact_memory intact rfl
  obtain ⟨t,tail,frame,returned,value,stack,saved,mem⟩ := exit_endpoint entry next.frame pc next.stack spill
  refine ⟨t,_,move.append tail,frame,returned,?_,stack,saved,mem⟩
  exact value.trans (by simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put])

theorem finish_after_second {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 61 s)
    (first second : Address) (left : s.regs.get? .x22 = some first)
    (right : s.regs.get? .x10 = some second) (intact : SpillIntact p initial s) :
    ∃ t trace, Replay p base (link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some (first ||| second) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧ t.mem = s.mem := by
  obtain ⟨combine,next⟩ := cursor.orAt (j := (62 : SiteIndex)) entry .x22 .x22 .x10 first second
    (by simpa [prepared,Gpr.read,read_put_other] using left)
    (by simpa [prepared,Gpr.read,read_put_other] using right) rfl rfl
  have known : (writeAdvance base 61 s .x22 (first ||| second) (sitePC base 62)).regs.get? .x22 =
      some (first ||| second) := by simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put]
  have spill : SpillIntact p initial (writeAdvance base 61 s .x22 (first ||| second) (sitePC base 62)) :=
    spill_intact_memory intact rfl
  obtain ⟨t,tail,tailPath,frame,pc,value,stack,saved,mem⟩ := finish_status entry next _ known spill
  exact ⟨t,_,combine.append tailPath,frame,pc,value,stack,saved,mem⟩

theorem ipv4_zero_returns {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) (zero : port p s = 0#64) :
    ∃ first old t trace, Replay p base (link s) s trace t ∧ Frame p s t ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = some (firstCode p first) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      Frame p s first ∧ FirstLoans s base first false ∧ first.mem = (spillMemory p s 13).mem ∧
      first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p first old ∧ t.mem = old.mem := by
  obtain ⟨first,old,mid,trace,path,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv4_port_dispatch entry family4
  have cursor : Cursor p s base 62 mid := by simpa [zero] using c
  have intact : SpillIntact p s mid := spill_intact_memory spill memory
  obtain ⟨t,tail,tailPath,frame,pc,value,stack,saved,mem⟩ := finish_status entry cursor _ r22 intact
  exact ⟨first,old,t,_,path.append tailPath,frame,pc,value,stack,saved,firstFrame,firstLoans,firstMemory,firstState,ready,result,mem.trans memory⟩

theorem ipv6_zero_returns {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (zero : port p s = 0#64) :
    ∃ first old t trace, Replay p base (link s) s trace t ∧ Frame p s t ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = some (firstCode p first) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      Frame p s first ∧ FirstLoans s base first true ∧ first.mem = (spillMemory p s 13).mem ∧
      first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p first old ∧ t.mem = old.mem := by
  obtain ⟨first,old,mid,trace,path,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_port_dispatch entry family6
  have cursor : Cursor p s base 62 mid := by simpa [zero] using c
  have intact : SpillIntact p s mid := spill_intact_memory spill memory
  obtain ⟨t,tail,tailPath,frame,pc,value,stack,saved,mem⟩ := finish_status entry cursor _ r22 intact
  exact ⟨first,old,t,_,path.append tailPath,frame,pc,value,stack,saved,firstFrame,firstLoans,firstMemory,firstState,ready,result,mem.trans memory⟩

theorem ipv4_nonzero_returns {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) (nonzero : port p s ≠ 0#64) :
    ∃ first old storeInput second mid t trace,
      Replay p base (link s) s trace t ∧ Frame p s t ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = some (firstCode p first ||| firstCode p second) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      Frame p s first ∧ FirstLoans s base first false ∧ first.mem = (spillMemory p s 13).mem ∧
      first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p first old ∧ Frame p s second ∧ second.regs.get? .x10 = some (stateAddress s) ∧
      second.regs.get? .x11 = some (base - 3064#64) ∧ second.regs.get? .x12 = some 3 ∧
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
  obtain ⟨first,old,storeInput,second,mid,pretrace,child,path,c,frame,state,key,keySize,value,valueSize,r22,firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,ready,done,result,same,pointer,storeValue,storeLength,bytes,spill⟩ :=
    ipv4_after_second entry family4 nonzero
  have r10 : mid.regs.get? .x10 = some (firstCode p second) := result.1
  obtain ⟨t,tail,tailPath,finalFrame,pc,rv,stack,saved,mem⟩ :=
    finish_after_second entry c _ _ r22 r10 spill
  exact ⟨first,old,storeInput,second,mid,t,_,path.append tailPath,finalFrame,pc,rv,stack,saved,
    firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,frame,state,key,keySize,value,valueSize,ready,result,mem,same,pointer,storeValue,storeLength,bytes⟩

theorem ipv6_nonzero_returns {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ first old storeInput second mid t trace,
      Replay p base (link s) s trace t ∧ Frame p s t ∧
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
  obtain ⟨first,old,storeInput,second,mid,pretrace,child,path,c,frame,state,key,keySize,value,valueSize,r22,firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,ready,done,result,same,pointer,storeValue,storeLength,bytes,spill⟩ :=
    ipv6_after_second entry family6 nonzero
  have r10 : mid.regs.get? .x10 = some (firstCode p second) := result.1
  obtain ⟨t,tail,tailPath,finalFrame,pc,rv,stack,saved,mem⟩ :=
    finish_after_second entry c _ _ r22 r10 spill
  exact ⟨first,old,storeInput,second,mid,t,_,path.append tailPath,finalFrame,pc,rv,stack,saved,
    firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,frame,state,key,keySize,value,valueSize,ready,result,mem,same,pointer,storeValue,storeLength,bytes⟩

theorem unsupported_returns {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (not4 : family p s ≠ 4#64) (not6 : family p s ≠ 6#64) :
    ∃ t trace, Replay p base (link s) s trace t ∧ Frame p s t ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = some 0 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,c,r9,r18,r22,r5,present,memory⟩ := family_dispatch entry
  have c32 : Cursor p s base 32 u := by simpa [not4] using c
  obtain ⟨init,c33⟩ := c32.addAt (j := (33 : SiteIndex)) entry .x17 .zero 0 6 rfl rfl rfl
  obtain ⟨branch,c62⟩ := c33.notEqualAt (j := (62 : SiteIndex)) entry .x5 .x17 (family p s) 6 true 88
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [not6]) rfl
  have known : (jumpTo (writeAdvance base 32 u .x17 6 (sitePC base 33)) (sitePC base 62)).regs.get? .x22 = some 0 := by
    simpa [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r22
  have intact : SpillIntact p s (jumpTo (writeAdvance base 32 u .x17 6 (sitePC base 33)) (sitePC base 62)) :=
    spill_initial memory
  obtain ⟨t,tail,tailPath,frame,pc,value,stack,saved,mem⟩ := finish_status entry c62 0 known intact
  exact ⟨t,_,(start.append init).append (branch.append tailPath),frame,pc,value,stack,saved,mem.trans memory⟩

end Discv5.SetEndpoint.RISCV64
