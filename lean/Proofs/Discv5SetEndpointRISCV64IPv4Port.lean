import Proofs.Discv5SetEndpointRISCV64FirstCall
import Proofs.Discv5SetEndpointRISCV64SpillChild

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem SavedPresent.jumpTo {s : Machine} (h : SavedPresent s) (next : Address) :
    SavedPresent (jumpTo s next) := (h.put .nextPC next).put .PC next

theorem SavedPresent.enterStoreBE {s : Machine} (h : SavedPresent s) (base : Address) (off : Nat) :
    SavedPresent (enterStoreBE base off s) :=
  ((h.put .nextPC _).put .x1 _).put .PC _

def firstCode (p : Placement) (s : Machine) : Address :=
  let (outcome, _) := Discv5.EntrySet.update (Discv5.EntrySet.RISCV64.oldEntries p s)
    (Discv5.EntrySet.RISCV64.input p s)
  Discv5.EntrySet.RISCV64.returnCode outcome

theorem ipv4_port_setup {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Cursor p s base 45 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3064#64) ∧
      t.regs.get? .x20 = some 3 ∧ Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,pretrace,child,path,firstFrame,firstLoans,firstMemory,firstState,ready,done,result,c,present,r9,r18,r22,bound⟩ := ipv4_after_first_call entry family4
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
  refine ⟨u,v,_,_,((((path.append a).append b).append d).append e).append f,c45,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,?_,?_⟩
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

theorem ipv4_load_port {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Cursor p s base 46 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3064#64) ∧
      t.regs.get? .x20 = some 3 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv4_port_setup entry family4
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
  refine ⟨u,v,_,_,path.append load,cl,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · exact memory
  · exact present.writeAdvance _ _ _ _ _
  all_goals simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,port, same,memory,r9,r18,r22,r19,r20]

theorem ipv4_port_dispatch {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧
      (if port p s = 0#64 then Cursor p s base 62 t else Cursor p s base 47 t) ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3064#64) ∧
      t.regs.get? .x20 = some 3 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv4_load_port entry family4
  by_cases zero : port p s = 0#64
  · obtain ⟨branch,next⟩ := c.equalAt (j := (62 : SiteIndex)) entry .x5 .zero (port p s) 0 true 44
      (by simpa [prepared,Gpr.read,read_put_other] using r5) rfl rfl (by simp [zero]) rfl
    refine ⟨u,v,_,_,path.append branch,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simpa [zero] using next
    · exact memory
    · exact present.jumpTo _
    all_goals simp [jumpTo,read_put_other,memory,r9,r18,r22,r19,r20,r5]
  · obtain ⟨branch,next⟩ := c.equalAt (j := (47 : SiteIndex)) entry .x5 .zero (port p s) 0 false 44
      (by simpa [prepared,Gpr.read,read_put_other] using r5) rfl rfl (by simp [zero]) rfl
    refine ⟨u,v,_,_,path.append branch,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simpa [zero] using next
    · exact memory
    · exact present.jumpTo _
    all_goals simp [jumpTo,read_put_other,memory,r9,r18,r22,r19,r20,r5]

def portWidth (p : Placement) (s : Machine) : Address :=
  if (port p s).toNat < 256 then 1 else 2

theorem ipv4_port_width {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Cursor p s base 51 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3064#64) ∧
      t.regs.get? .x20 = some 3 ∧ t.regs.get? .x5 = some (port p s) ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv4_port_dispatch entry family4
  have c47 : Cursor p s base 47 t := by simpa [nonzero] using c
  obtain ⟨a,c48⟩ := c47.addAt (j := (48 : SiteIndex)) entry .x21 .zero 0 2 rfl rfl rfl
  obtain ⟨b,c49⟩ := c48.addAt (j := (49 : SiteIndex)) entry .x17 .zero 0 256 rfl rfl rfl
  by_cases small : (port p s).toNat < 256
  · obtain ⟨branch,c50⟩ := c49.orderAt (j := (50 : SiteIndex)) entry .x5 .x17 (port p s) 256 false false 6
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [small] <;> omega) rfl
    obtain ⟨last,c51⟩ := c50.addAt (j := (51 : SiteIndex)) entry .x21 .zero 0 1 rfl rfl rfl
    refine ⟨u,v,_,_,(((path.append a).append b).append branch).append last,c51,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · exact memory
    · exact (((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).jumpTo _).writeAdvance _ _ _ _ _
    all_goals simp [portWidth,small,jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5]
  · obtain ⟨branch,c51⟩ := c49.orderAt (j := (51 : SiteIndex)) entry .x5 .x17 (port p s) 256 false true 6
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [small] <;> omega) rfl
    refine ⟨u,v,_,_,((path.append a).append b).append branch,c51,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · exact memory
    · exact ((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).jumpTo _
    all_goals simp [portWidth,small,jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5]

theorem Cursor.stackAddressAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst : Gpr) (imm : BitVec 12)
    (opcode : (siteAt i).scalar = .ITYPE (imm, .Regidx 2, .Regidx dst.number, .ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s dst ((localStack initial).base + imm.signExtend 64) (sitePC base j)
    Replay p base (link initial) s [.caller (observation s base i)] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ ?_ next
  rw [opcode]
  apply Discv5.Bucket.RISCV64.add_immediate imm (.Regidx 2) (.Regidx dst.number) (localStack initial).base
  · have known : (prepared base i s).regs.get? .x2 = some (localStack initial).base := by
      simpa [prepared,read_put_other] using c.stack
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read _ .x2 _ known]
  · exact dst.run_write _ _

theorem ipv4_store_arguments {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Cursor p s base 54 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3064#64) ∧
      t.regs.get? .x20 = some 3 ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      t.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x11 = some (port p s) ∧ t.regs.get? .x12 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,r5,r21,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv4_port_width entry family4 nonzero
  obtain ⟨a,c52⟩ := c.stackAddressAt (j := (52 : SiteIndex)) entry .x10 112 rfl rfl
  obtain ⟨b,c53⟩ := c52.moveAt (j := (53 : SiteIndex)) entry .x11 .x5 (port p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5) rfl rfl
  obtain ⟨d,c54⟩ := c53.moveAt (j := (54 : SiteIndex)) entry .x12 .x21 (portWidth p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r21) rfl rfl
  refine ⟨u,v,_,_,((path.append a).append b).append d,c54,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · exact memory
  · exact ((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5,r21]

theorem store_be_halfword {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Sail.BitVec.access (storeBEPC base) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  change (base - 4816#64).toNat % 2 = 0
  rw [BitVec.toNat_sub_of_le (show (4816#64).toNat ≤ base.toNat by
    have h := entry.below
    simp only [BitVec.toNat_ofNat] at *
    omega)]
  have low := entry.below
  have align := entry.alignment
  simp only [BitVec.toNat_ofNat] at *
  omega

theorem ipv4_enters_store {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Frame p s t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .PC = some (storeBEPC base) ∧ t.regs.get? .x1 = some (resumePC base 150) ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some (firstCode p u) ∧
      t.regs.get? .x19 = some (base - 3064#64) ∧ t.regs.get? .x20 = some 3 ∧
      t.regs.get? .x21 = some (portWidth p s) ∧ t.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x11 = some (port p s) ∧ t.regs.get? .x12 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,r21,r10,r11,r12,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv4_store_arguments entry family4 nonzero
  obtain ⟨call,frame,pc,ret,_⟩ := enter_store_be entry c.frame 54 c.pc (-4966) rfl rfl rfl (store_be_halfword entry)
  refine ⟨u,v,_,_,path.append call,frame,?_,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · exact memory
  · exact present.enterStoreBE _ _
  all_goals simp [enterStoreBE,read_put_other,memory,c.stack,r9,r18,r22,r19,r20,r21,r10,r11,r12]

end Discv5.SetEndpoint.RISCV64
