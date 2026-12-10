import Proofs.Discv5SetEndpointX86_64Restore

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem saved_address_piece {s : Cpu}
    {i j : Nat} (hi : i < 6) (hj : j < 8) :
    ∃ k, 112 ≤ k ∧ k < 160 ∧ saveAddress s i + BitVec.ofNat 64 j =
      (stack s).base + BitVec.ofNat 64 k := by
  refine ⟨160-8*(i+1)+j, by omega, by omega, ?_⟩
  have split : 160 = 8*(i+1)+(160-8*(i+1)) := by omega
  change s.regs.rsp - BitVec.ofNat 64 (8*(i+1)) + BitVec.ofNat 64 j =
    s.regs.rsp - BitVec.ofNat 64 160 + BitVec.ofNat 64 (160-8*(i+1)+j)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  rw [show BitVec.ofNat 64 160 = BitVec.ofNat 64 (8*(i+1)) + BitVec.ofNat 64 (160-8*(i+1)) from by
    rw [← BitVec.ofNat_add, ← split], ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem saved_not_child {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {i j : Nat} (hi : i < 6) (hj : j < 8) :
    ¬(Discv5.EntrySet.X86_64.stack u).Contains (saveAddress s i + BitVec.ofNat 64 j) := by
  obtain ⟨k,low,high,address⟩ := saved_address_piece hi hj
  intro hit
  rw [child_stack_eq sp,address] at hit
  have valid := entry.readValid (stack s) (by simp [readRegions])
  change (stack s).base.toNat+160 ≤ 2^64 at valid
  change (stack s).base.toNat ≤ ((stack s).base+BitVec.ofNat 64 k).toNat ∧
    ((stack s).base+BitVec.ofNat 64 k).toNat < (stack s).base.toNat+80 at hit
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega : (stack s).base.toNat+k < 2^64)] at hit
  omega

theorem saved_not_low_piece {g : Grants} {s : Cpu} (entry : Entry g s)
    {off n i j : Nat} (limit : off+n ≤ 112) (start : off < 160) (hi : i < 6) (hj : j < 8) :
    ¬(Discv5.EntrySet.X86_64.piece (stack s) off n).Contains (saveAddress s i + BitVec.ofNat 64 j) := by
  obtain ⟨k,low,high,address⟩ := saved_address_piece hi hj
  intro hit
  rw [address] at hit
  have valid := entry.readValid (stack s) (by simp [readRegions])
  change (stack s).base.toNat+160 ≤ 2^64 at valid
  change ((stack s).base+BitVec.ofNat 64 off).toNat ≤ ((stack s).base+BitVec.ofNat 64 k).toNat ∧
    ((stack s).base+BitVec.ofNat 64 k).toNat < ((stack s).base+BitVec.ofNat 64 off).toNat+n at hit
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2^64), Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega : (stack s).base.toNat+off < 2^64),
    Nat.mod_eq_of_lt (by omega : (stack s).base.toNat+k < 2^64)] at hit
  omega

theorem saved_not_return {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {i j : Nat} (hi : i < 6) (hj : j < 8) :
    ¬(Discv5.EntrySet.X86_64.returnSlot u).Contains (saveAddress s i + BitVec.ofNat 64 j) := by
  rw [child_return_eq sp]
  exact saved_not_low_piece entry (off:=80) (n:=8) (by decide) (by decide) hi hj

theorem saved_not_port {g : Grants} {s : Cpu} (entry : Entry g s)
    {n i j : Nat} (width : n ≤ 8) (hi : i < 6) (hj : j < 8) :
    ¬(portValue s n).Contains (saveAddress s i + BitVec.ofNat 64 j) := by
  exact saved_not_low_piece entry (off:=88) (n:=n) (by omega) (by decide) hi hj

theorem child_preserves_saved {g : Grants} {s u t : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64)
    (tableEq : Discv5.EntrySet.X86_64.table u = table s)
    (result : Discv5.EntrySet.X86_64.Result u t) {i : Nat} (hi : i < 6) :
    t.mem.readN (saveAddress s i) 8 = u.mem.readN (saveAddress s i) 8 := by
  apply Mem.readN_congr
  intro j hj
  apply result.2.2.2.2
  · exact saved_not_child entry sp hi hj
  · rw [tableEq]
    intro hit
    exact entry.stackApart (table s) (by simp) _ (sp_saved entry hi hj) hit

theorem linked_preserves_saved {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (site : Site) (target : Address)
    {i : Nat} (hi : i < 6) :
    (linked s initial.rip site target).mem.readN (saveAddress initial i) 8 =
      s.mem.readN (saveAddress initial i) 8 := by
  apply Discv5.ENRTextDecode.X86_64.word_read_unchanged
  intro j hj k hk equal
  let u := linked s initial.rip site target
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,sp]
    bv_decide
  have slot : (Discv5.EntrySet.X86_64.returnSlot u).Contains (s.regs.rsp-8#64+BitVec.ofNat 64 k) := by
    have valid := child_return_valid entry usp
    have hit := Discv5.Bucket.X86_64.offset_in valid hk
    exact hit
  exact saved_not_return entry usp hi hj (equal ▸ slot)

theorem store_preserves_saved {g : Grants} {initial s t : Cpu}
    {child : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8)
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child)
    {i : Nat} (hi : i < 6) : t.mem.readN (saveAddress initial i) 8 = s.mem.readN (saveAddress initial i) 8 := by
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
  have stable : t.mem.readN (saveAddress initial i) 8 = u.mem.readN (saveAddress initial i) 8 := by
    apply Mem.readN_congr
    intro j hj
    apply safe.2.2.2
    rw [store_output_piece usp ptr]
    exact saved_not_port entry uw hi hj
  exact stable.trans (linked_preserves_saved entry vsp 43 (storeBETarget initial.rip) hi)

theorem return_byte_parent {g : Grants} {s : Cpu} (entry : Entry g s) {i : Nat} (hi : i < 8) :
    (returnSlot s).Contains (s.regs.rsp+BitVec.ofNat 64 i) :=
  Discv5.Bucket.X86_64.offset_in (entry.readValid (returnSlot s) (by simp [readRegions])) hi

theorem child_preserves_return {g : Grants} {s u t : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64)
    (tableEq : Discv5.EntrySet.X86_64.table u = table s)
    (result : Discv5.EntrySet.X86_64.Result u t) :
    t.mem.readSize .q s.regs.rsp = u.mem.readSize .q s.regs.rsp := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply result.2.2.2.2
  · intro hit
    exact entry.stackApart (returnSlot s) (by simp) _ (child_stack_subset sp _ hit) (return_byte_parent entry hi)
  · rw [tableEq]
    intro hit
    exact entry.tableApart (returnSlot s) (by simp) _ hit (return_byte_parent entry hi)

theorem linked_preserves_return {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (site : Site) (target : Address) :
    (linked s initial.rip site target).mem.readSize .q initial.regs.rsp =
      s.mem.readSize .q initial.regs.rsp := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  change (s.mem.writeN (s.regs.rsp-8#64) (sitePC initial.rip site+5#64) 8).read _ = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro j hj same
  exact entry.stackApart (returnSlot initial) (by simp) _
    (same.symm ▸ call_slot_in_stack entry sp j hj) (return_byte_parent entry hi)

theorem store_preserves_return {g : Grants} {initial s t : Cpu}
    {child : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8)
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child) :
    t.mem.readSize .q initial.regs.rsp = s.mem.readSize .q initial.regs.rsp := by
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
  have stable : t.mem.readSize .q initial.regs.rsp = u.mem.readSize .q initial.regs.rsp := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply safe.2.2.2
    intro hit
    rw [store_output_piece usp ptr] at hit
    have parent := Discv5.EntrySet.X86_64.piece_subset (entry.readValid (stack initial) (by simp [readRegions]))
      (off:=88) (n:=u.regs.rdx.toNat) (by change 88+u.regs.rdx.toNat ≤ 160; omega)
      (by change 88 < 160; decide) hit
    exact entry.stackApart (returnSlot initial) (by simp) _ parent (return_byte_parent entry hi)
  exact stable.trans (linked_preserves_return entry vsp 43 (storeBETarget initial.rip))

/-- The table child preserves the saved words and return address across its call instruction. -/
theorem entry_call_preserves_stack {g : Grants} {initial s t : Cpu} (entry : Entry g initial)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (pointer : s.regs.rdi = initial.regs.rdi)
    {i : Site} (result : Discv5.EntrySet.X86_64.Result
      (linked s initial.rip i (entrySetTarget initial.rip)) t) :
    (∀ j < 6, t.mem.readN (saveAddress initial j) 8 = s.mem.readN (saveAddress initial j) 8) ∧
    t.mem.readSize .q initial.regs.rsp = s.mem.readSize .q initial.regs.rsp := by
  let u := linked s initial.rip i (entrySetTarget initial.rip)
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,sp]
    bv_decide
  have tableEq : Discv5.EntrySet.X86_64.table u = table initial := by
    simp [u,linked,Regs.set,Discv5.EntrySet.X86_64.table,Discv5.EntrySet.X86_64.countAddress,
      Discv5.EntrySet.X86_64.stateAddress,Discv5.SetEndpoint.X86_64.table,pointer]
  constructor
  · intro j hj
    exact (child_preserves_saved entry usp tableEq result hj).trans
      (linked_preserves_saved entry sp i (entrySetTarget initial.rip) hj)
  · exact (child_preserves_return entry usp tableEq result).trans
      (linked_preserves_return entry sp i (entrySetTarget initial.rip))

end Discv5.SetEndpoint.X86_64
