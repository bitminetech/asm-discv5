import Proofs.Discv5SetEndpointRISCV64StoreBoundary

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem ipv4_second_arguments {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v w t trace, Replay p base (link s) s trace t ∧ Cursor p s base 60 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧
      t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some (base - 3064#64) ∧
      t.regs.get? .x12 = some 3 ∧ t.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x14 = some (portWidth p s) ∧ Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧
      w.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      w.regs.get? .x11 = some (port p s) ∧ w.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p v).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output w).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer w + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue w)
            (Discv5.StoreBE.RISCV64.output w).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨u,v,w,z,trace,path,c,present,r9,r18,r22,r19,r20,r21,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,same,bytes,spill⟩ :=
    ipv4_after_store entry family4 nonzero
  obtain ⟨a,c56⟩ := c.moveAt (j := (56 : SiteIndex)) entry .x10 .x9 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using r9) rfl rfl
  obtain ⟨b,c57⟩ := c56.moveAt (j := (57 : SiteIndex)) entry .x11 .x19 (base - 3064#64)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r19) rfl rfl
  obtain ⟨d,c58⟩ := c57.moveAt (j := (58 : SiteIndex)) entry .x12 .x20 3
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r20) rfl rfl
  obtain ⟨e,c59⟩ := c58.stackAddressAt (j := (59 : SiteIndex)) entry .x13 112 rfl rfl
  obtain ⟨f,c60⟩ := c59.moveAt (j := (60 : SiteIndex)) entry .x14 .x21 (portWidth p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r21) rfl rfl
  refine ⟨u,v,w,_,_,((((path.append a).append b).append d).append e).append f,c60,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,?_,?_⟩
  · exact ((((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22,r19,r20,r21]
  · intro address hit
    exact same address hit
  · exact bytes
  · exact spill

theorem ipv4_enters_second {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v w t trace, Replay p base (link s) s trace t ∧ Frame p s t ∧ SavedPresent t ∧
      t.regs.get? .PC = some (entrySetPC base) ∧ t.regs.get? .x1 = some (resumePC base 164) ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some (firstCode p u) ∧
      t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some (base - 3064#64) ∧
      t.regs.get? .x12 = some 3 ∧ t.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x14 = some (portWidth p s) ∧ Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧
      w.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      w.regs.get? .x11 = some (port p s) ∧ w.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p v).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output w).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer w + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue w)
            (Discv5.StoreBE.RISCV64.output w).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨u,v,w,z,trace,path,c,present,r9,r18,r22,r10,r11,r12,r13,r14,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,same,bytes,spill⟩ :=
    ipv4_second_arguments entry family4 nonzero
  obtain ⟨call,frame,pc,ret,_⟩ := enter_entry_set entry c.frame 60 c.pc (-708) rfl rfl rfl (entry_set_halfword entry)
  refine ⟨u,v,w,_,_,path.append call,frame,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,?_,?_⟩
  · exact ((present.put .nextPC _).put .x1 _).put .PC _
  all_goals try simp [enterEntrySet,read_put_other,c.stack,r9,r18,r22,r10,r11,r12,r13,r14]
  · exact same
  · exact bytes
  · exact spill

end Discv5.SetEndpoint.RISCV64
