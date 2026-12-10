import Proofs.Discv5SetEndpointRISCV64PublicIPv6

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def registerTrace (s : Machine) (base : Address) (indices : List SiteIndex) : List Event :=
  indices.map (fun i => .caller (observation s base i))

theorem plain_observation (s : Machine) (base : Address) (i : SiteIndex)
    (plain : dataSite i = false) (t : Machine) :
    observation t base i = observation s base i := register_observation_public i plain

def widthTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
   registerTrace s base [47,48,49] ++
     (if (port p s).toNat < 256 then registerTrace s base [50] else [])

def toStoreTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  widthTrace p s base ++ registerTrace s base [51,52,53,54]

def PortSetup (p : Placement) (s : Machine) (base : Address) (start first old : Machine) (v6 : Bool) : Prop :=
  Cursor p s base 47 start ∧ start.mem = old.mem ∧ SavedPresent start ∧
  start.regs.get? .x9 = some (stateAddress s) ∧ start.regs.get? .x18 = some (endpointAddress s) ∧
  start.regs.get? .x22 = some (firstCode p first) ∧
  start.regs.get? .x19 = some (if v6 then base - 3056#64 else base - 3064#64) ∧
  start.regs.get? .x20 = some (if v6 then 4 else 3) ∧ start.regs.get? .x5 = some (port p s) ∧
  Frame p s first ∧ FirstLoans s base first v6 ∧ first.mem = (spillMemory p s 13).mem ∧
  first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧
  Discv5.EntrySet.RISCV64.Result p first old ∧ SpillIntact p s old

theorem port_public_port_width {p : Placement} {s start first old : Machine} {base : Address}
    (entry : Entry p s base) (v6 : Bool) (setup : PortSetup p s base start first old v6) :
    ∃ t, Replay p base (link s) start (widthTrace p s base) t ∧ Cursor p s base 51 t ∧ t.mem = old.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p first) ∧ t.regs.get? .x19 = some ((if v6 then base - 3056#64 else base - 3064#64)) ∧
      t.regs.get? .x20 = some (if v6 then 4 else 3) ∧ t.regs.get? .x5 = some (port p s) ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      Frame p s first ∧ FirstLoans s base first v6 ∧ first.mem = (spillMemory p s 13).mem ∧ first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p first old ∧ SpillIntact p s old := by
  obtain ⟨c47,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := setup
  have path := Replay.done (p := p) (base := base) (stop := link s) start
  obtain ⟨a,c48⟩ := c47.addAt (j := (48 : SiteIndex)) entry .x21 .zero 0 2 rfl rfl rfl
  obtain ⟨b,c49⟩ := c48.addAt (j := (49 : SiteIndex)) entry .x17 .zero 0 256 rfl rfl rfl
  by_cases small : (port p s).toNat < 256
  · obtain ⟨branch,c50⟩ := c49.orderAt (j := (50 : SiteIndex)) entry .x5 .x17 (port p s) 256 false false 6
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [small] <;> omega) rfl
    obtain ⟨last,c51⟩ := c50.addAt (j := (51 : SiteIndex)) entry .x21 .zero 0 1 rfl rfl rfl
    have run := (((path.append a).append b).append branch).append last
    simp only [plain_observation s base 47 rfl, plain_observation s base 48 rfl, plain_observation s base 49 rfl, plain_observation s base 50 rfl] at run
    refine ⟨_,?_,c51,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simpa only [widthTrace,registerTrace,small,List.map_cons,List.map_nil,List.nil_append,List.append_assoc,List.singleton_append] using run
    · exact memory
    · exact (((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).jumpTo _).writeAdvance _ _ _ _ _
    all_goals simp [portWidth,small,jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5]
  · obtain ⟨branch,c51⟩ := c49.orderAt (j := (51 : SiteIndex)) entry .x5 .x17 (port p s) 256 false true 6
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [small] <;> omega) rfl
    have run := ((path.append a).append b).append branch
    simp only [plain_observation s base 47 rfl, plain_observation s base 48 rfl, plain_observation s base 49 rfl] at run
    refine ⟨_,?_,c51,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simpa only [widthTrace,registerTrace,small,List.map_cons,List.map_nil,List.nil_append,List.append_assoc,List.singleton_append] using run
    · exact memory
    · exact ((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).jumpTo _
    all_goals simp [portWidth,small,jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5]


theorem port_public_store_arguments {p : Placement} {s start first old : Machine} {base : Address}
    (entry : Entry p s base) (v6 : Bool) (setup : PortSetup p s base start first old v6) :
    ∃ t, Replay p base (link s) start (widthTrace p s base ++ registerTrace s base [51,52,53]) t ∧ Cursor p s base 54 t ∧ t.mem = old.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p first) ∧ t.regs.get? .x19 = some ((if v6 then base - 3056#64 else base - 3064#64)) ∧
      t.regs.get? .x20 = some (if v6 then 4 else 3) ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      t.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x11 = some (port p s) ∧ t.regs.get? .x12 = some (portWidth p s) ∧
      Frame p s first ∧ FirstLoans s base first v6 ∧ first.mem = (spillMemory p s 13).mem ∧ first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p first old ∧ SpillIntact p s old := by
  obtain ⟨t,path,c,memory,present,r9,r18,r22,r19,r20,r5,r21,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := port_public_port_width entry v6 setup
  obtain ⟨a,c52⟩ := c.stackAddressAt (j := (52 : SiteIndex)) entry .x10 112 rfl rfl
  obtain ⟨b,c53⟩ := c52.moveAt (j := (53 : SiteIndex)) entry .x11 .x5 (port p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5) rfl rfl
  obtain ⟨d,c54⟩ := c53.moveAt (j := (54 : SiteIndex)) entry .x12 .x21 (portWidth p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r21) rfl rfl
  have run := ((path.append a).append b).append d
  simp only [plain_observation s base 51 rfl, plain_observation s base 52 rfl, plain_observation s base 53 rfl] at run
  refine ⟨_,?_,c54,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · simpa only [registerTrace,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] using run
  · exact memory
  · exact ((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5,r21]


theorem port_public_enters_store {p : Placement} {s start first old : Machine} {base : Address}
    (entry : Entry p s base) (v6 : Bool) (setup : PortSetup p s base start first old v6) :
    ∃ t, Replay p base (link s) start (toStoreTrace p s base) t ∧ Frame p s t ∧ t.mem = old.mem ∧ SavedPresent t ∧
      t.regs.get? .PC = some (storeBEPC base) ∧ t.regs.get? .x1 = some (resumePC base 150) ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some (firstCode p first) ∧
      t.regs.get? .x19 = some ((if v6 then base - 3056#64 else base - 3064#64)) ∧ t.regs.get? .x20 = some (if v6 then 4 else 3) ∧
      t.regs.get? .x21 = some (portWidth p s) ∧ t.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x11 = some (port p s) ∧ t.regs.get? .x12 = some (portWidth p s) ∧
      Frame p s first ∧ FirstLoans s base first v6 ∧ first.mem = (spillMemory p s 13).mem ∧ first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p first old ∧ SpillIntact p s old := by
  obtain ⟨t,path,c,memory,present,r9,r18,r22,r19,r20,r21,r10,r11,r12,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := port_public_store_arguments entry v6 setup
  obtain ⟨call,frame,pc,ret,_⟩ := enter_store_be entry c.frame 54 c.pc (-4966) rfl rfl rfl (store_be_halfword entry)
  have run := path.append call
  simp only [plain_observation s base 54 rfl] at run
  refine ⟨_,?_,frame,?_,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · simpa only [toStoreTrace,registerTrace,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] using run
  · exact memory
  · exact present.enterStoreBE _ _
  all_goals simp [enterStoreBE,read_put_other,memory,c.stack,r9,r18,r22,r19,r20,r21,r10,r11,r12]


theorem port_public_after_store {p : Placement} {s start first old : Machine} {base : Address}
    (entry : Entry p s base) (v6 : Bool) (setup : PortSetup p s base start first old v6) :
    ∃ storeInput t child, Replay p base (link s) start (toStoreTrace p s base ++ child.map Event.storeBE) t ∧
      storeInput.regs.get? .x2 = some (localStack s).base ∧ storeInput.regs.get? .x1 = some (resumePC base 150) ∧
      Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) storeInput ∧
      Discv5.StoreBE.RISCV64.Call (storeBEPC base) storeInput t child ∧ Cursor p s base 55 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p first) ∧ t.regs.get? .x19 = some ((if v6 then base - 3056#64 else base - 3064#64)) ∧
      t.regs.get? .x20 = some (if v6 then 4 else 3) ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      Frame p s first ∧ FirstLoans s base first v6 ∧ first.mem = (spillMemory p s 13).mem ∧ first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p first old ∧
      storeInput.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      storeInput.regs.get? .x11 = some (port p s) ∧ storeInput.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p old).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output storeInput).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer storeInput + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue storeInput)
            (Discv5.StoreBE.RISCV64.output storeInput).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨w,path,frame,memory,present,pc,ret,sp,r9,r18,r22,r19,r20,r21,pointer,value,length,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ :=
    port_public_enters_store entry v6 setup
  obtain ⟨t,child,childPath,call,next,kept,returned,stackEq,count,tableSame,bytes⟩ :=
    ipv4_store_call entry frame pc ret sp pointer value length
  have storeReady := ipv4_store_entry entry frame pc ret sp pointer value length
  have pc' : t.regs.get? .PC = some (sitePC base 55) := by simpa [resumePC,sitePC,siteAt,sites] using returned
  have stack' : t.regs.get? .x2 = some (localStack s).base := stackEq.trans sp
  refine ⟨w,t,child,path.append childPath,sp,ret,storeReady,call,⟨next,pc',stack'⟩,store_saved_present present kept,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,bytes,?_⟩
  · exact (kept.protectedRegisters .x9 rfl).trans r9
  · exact (kept.protectedRegisters .x18 rfl).trans r18
  · exact (kept.protectedRegisters .x22 rfl).trans r22
  · exact (kept.protectedRegisters .x19 rfl).trans r19
  · exact (kept.protectedRegisters .x20 rfl).trans r20
  · exact (kept.protectedRegisters .x21 rfl).trans r21
  · intro a hit
    rw [tableSame a hit]
    change (w.mem[(p.physical a).toNat]?).getD 0 = (old.mem[(p.physical a).toNat]?).getD 0
    rw [memory]
  · exact store_spill_preserved entry pointer length storeReady call (spill_intact_memory spill memory)


theorem port_public_second_arguments {p : Placement} {s start first old : Machine} {base : Address}
    (entry : Entry p s base) (v6 : Bool) (setup : PortSetup p s base start first old v6) :
    ∃ w storeOut t child, Replay p base (link s) start (toStoreTrace p s base ++ child.map Event.storeBE ++ registerTrace s base [55,56,57,58,59]) t ∧
      w.regs.get? .x2 = some (localStack s).base ∧ w.regs.get? .x1 = some (resumePC base 150) ∧
      Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) w ∧
      Discv5.StoreBE.RISCV64.Call (storeBEPC base) w storeOut child ∧ Cursor p s base 60 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p first) ∧
      t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some ((if v6 then base - 3056#64 else base - 3064#64)) ∧
      t.regs.get? .x12 = some (if v6 then 4 else 3) ∧ t.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x14 = some (portWidth p s) ∧ Frame p s first ∧ FirstLoans s base first v6 ∧ first.mem = (spillMemory p s 13).mem ∧ first.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p first old ∧
      w.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      w.regs.get? .x11 = some (port p s) ∧ w.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p old).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output w).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer w + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue w)
            (Discv5.StoreBE.RISCV64.output w).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨w,z,child,path,storeSP,storeRet,storeReady,storeDone,c,present,r9,r18,r22,r19,r20,r21,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,same,bytes,spill⟩ :=
    port_public_after_store entry v6 setup
  obtain ⟨a,c56⟩ := c.moveAt (j := (56 : SiteIndex)) entry .x10 .x9 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using r9) rfl rfl
  obtain ⟨b,c57⟩ := c56.moveAt (j := (57 : SiteIndex)) entry .x11 .x19 ((if v6 then base - 3056#64 else base - 3064#64))
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r19) rfl rfl
  obtain ⟨d,c58⟩ := c57.moveAt (j := (58 : SiteIndex)) entry .x12 .x20 (if v6 then 4 else 3)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r20) rfl rfl
  obtain ⟨e,c59⟩ := c58.stackAddressAt (j := (59 : SiteIndex)) entry .x13 112 rfl rfl
  obtain ⟨f,c60⟩ := c59.moveAt (j := (60 : SiteIndex)) entry .x14 .x21 (portWidth p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r21) rfl rfl
  have run := ((((path.append a).append b).append d).append e).append f
  simp only [plain_observation s base 55 rfl,plain_observation s base 56 rfl,plain_observation s base 57 rfl,
    plain_observation s base 58 rfl,plain_observation s base 59 rfl] at run
  refine ⟨w,z,_,child,?_,storeSP,storeRet,storeReady,storeDone,c60,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,?_,?_⟩
  · simpa only [registerTrace,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] using run
  · exact ((((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22,r19,r20,r21]
  · intro address hit
    exact same address hit
  · exact bytes
  · exact spill


theorem port_public_enters_second {p : Placement} {s start first old : Machine} {base : Address}
    (entry : Entry p s base) (v6 : Bool) (setup : PortSetup p s base start first old v6) :
    ∃ w storeOut t child, Replay p base (link s) start (toStoreTrace p s base ++ child.map Event.storeBE ++ registerTrace s base [55,56,57,58,59,60]) t ∧
      w.regs.get? .x2 = some (localStack s).base ∧ w.regs.get? .x1 = some (resumePC base 150) ∧
      Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) w ∧
      Discv5.StoreBE.RISCV64.Call (storeBEPC base) w storeOut child ∧ Frame p s t ∧ SavedPresent t ∧
      t.regs.get? .PC = some (entrySetPC base) ∧ t.regs.get? .x1 = some (resumePC base 164) ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some (firstCode p first) ∧
      t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some ((if v6 then base - 3056#64 else base - 3064#64)) ∧
      t.regs.get? .x12 = some (if v6 then 4 else 3) ∧ t.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x14 = some (portWidth p s) ∧ Frame p s first ∧ FirstLoans s base first v6 ∧ first.mem = (spillMemory p s 13).mem ∧ first.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p first old ∧
      w.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      w.regs.get? .x11 = some (port p s) ∧ w.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p old).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output w).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer w + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue w)
            (Discv5.StoreBE.RISCV64.output w).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨w,storeOut,z,child,path,storeSP,storeRet,storeReady,storeDone,c,present,r9,r18,r22,r10,r11,r12,r13,r14,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,same,bytes,spill⟩ :=
    port_public_second_arguments entry v6 setup
  obtain ⟨call,frame,pc,ret,_⟩ := enter_entry_set entry c.frame 60 c.pc (-708) rfl rfl rfl (entry_set_halfword entry)
  have run := path.append call
  rw [plain_observation s base 60 rfl] at run
  refine ⟨w,storeOut,_,child,?_,storeSP,storeRet,storeReady,storeDone,frame,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,?_,?_⟩
  · simpa only [registerTrace,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] using run
  · exact ((present.put .nextPC _).put .x1 _).put .PC _
  all_goals try simp [enterEntrySet,read_put_other,c.stack,r9,r18,r22,r10,r11,r12,r13,r14]
  · exact same
  · exact bytes
  · exact spill


theorem port_public_after_second {p : Placement} {s start first old : Machine} {base : Address}
    (entry : Entry p s base) (v6 : Bool) (setup : PortSetup p s base start first old v6) :
    ∃ storeInput storeOut second t storeChild child,
      Replay p base (link s) start (toStoreTrace p s base ++ storeChild.map Event.storeBE ++ registerTrace s base [55,56,57,58,59,60] ++ child.map Event.entrySet) t ∧
      storeInput.regs.get? .x2 = some (localStack s).base ∧ storeInput.regs.get? .x1 = some (resumePC base 150) ∧
      Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) storeInput ∧
      Discv5.StoreBE.RISCV64.Call (storeBEPC base) storeInput storeOut storeChild ∧
      second.regs.get? .x2 = some (localStack s).base ∧ second.regs.get? .x1 = some (resumePC base 164) ∧ Cursor p s base 61 t ∧
      Frame p s second ∧ second.regs.get? .x10 = some (stateAddress s) ∧ second.regs.get? .x11 = some ((if v6 then base - 3056#64 else base - 3064#64)) ∧
      second.regs.get? .x12 = some (if v6 then 4 else 3) ∧ second.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      second.regs.get? .x14 = some (portWidth p s) ∧
      t.regs.get? .x22 = some (firstCode p first) ∧
      Frame p s first ∧ FirstLoans s base first v6 ∧ first.mem = (spillMemory p s 13).mem ∧ first.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p first old ∧ Discv5.EntrySet.RISCV64.Entry p second (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) second t child ∧ Discv5.EntrySet.RISCV64.Result p second t ∧
      (∀ a, (table s).Contains a → (view p second).byteAt a = (view p old).byteAt a) ∧
      storeInput.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      storeInput.regs.get? .x11 = some (port p s) ∧ storeInput.regs.get? .x12 = some (portWidth p s) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output storeInput).size,
        (view p second).byteAt (Discv5.StoreBE.RISCV64.pointer storeInput + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue storeInput)
            (Discv5.StoreBE.RISCV64.output storeInput).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨storeInput,storeOut,second,storeChild,path,storeSP,storeRet,storeReady,storeDone,frame,saved,pc,ret,sp,r9,r18,r22,state,key,keySize,value,valueSize,firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,pointer,storeValue,storeLength,same,bytes,spill⟩ :=
    port_public_enters_second entry v6 setup
  cases v6
  case false =>
    have ready := ipv4_second_entry entry frame saved pc ret sp state key keySize value valueSize firstState same firstReady firstResult
    obtain ⟨t,child,pathChild,done,result,returned,stackEq,savedRegs,bound⟩ :=
      ipv4_second_child entry frame saved pc ret sp state key keySize value valueSize firstState same firstReady firstResult
    have frame' := ipv4_child_return_frame frame sp state ready done
    have pc' : t.regs.get? .PC = some (sitePC base 61) := by simpa [resumePC,sitePC,siteAt,sites] using returned
    have stack' : t.regs.get? .x2 = some (localStack s).base := stackEq.trans sp
    have r22' : t.regs.get? .x22 = some (firstCode p first) := by
      have h := savedRegs 7 (by decide)
      simpa [Discv5.Bucket.RISCV64.savedGpr,r22] using h
    exact ⟨storeInput,storeOut,second,t,storeChild,child,path.append pathChild,storeSP,storeRet,storeReady,storeDone,sp,ret,⟨frame',pc',stack'⟩,
      frame,state,key,keySize,value,valueSize,r22',firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,ready,done,result,same,pointer,storeValue,storeLength,bytes,child_spill_preserved entry sp state ready done spill⟩


  case true =>
    have ready := ipv6_second_entry entry frame saved pc ret sp state key keySize value valueSize firstState same firstReady firstResult
    obtain ⟨t,child,pathChild,done,result,returned,stackEq,savedRegs,bound⟩ :=
      ipv6_second_child entry frame saved pc ret sp state key keySize value valueSize firstState same firstReady firstResult
    have frame' := ipv4_child_return_frame frame sp state ready done
    have pc' : t.regs.get? .PC = some (sitePC base 61) := by simpa [resumePC,sitePC,siteAt,sites] using returned
    have stack' : t.regs.get? .x2 = some (localStack s).base := stackEq.trans sp
    have r22' : t.regs.get? .x22 = some (firstCode p first) := by
      have h := savedRegs 7 (by decide)
      simpa [Discv5.Bucket.RISCV64.savedGpr,r22] using h
    exact ⟨storeInput,storeOut,second,t,storeChild,child,path.append pathChild,storeSP,storeRet,storeReady,storeDone,sp,ret,⟨frame',pc',stack'⟩,
      frame,state,key,keySize,value,valueSize,r22',firstFrame,firstLoans,firstMemory,firstState,firstReady,firstResult,ready,done,result,same,pointer,storeValue,storeLength,bytes,child_spill_preserved entry sp state ready done spill⟩



end Discv5.SetEndpoint.RISCV64
