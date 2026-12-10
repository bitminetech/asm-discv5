import Proofs.Discv5SetEndpointX86_64PortSetup

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem caller_store_apart {g : Grants} {s : Cpu} (entry : Entry g s) :
    (callerCode s).Disjoint (storeCode s) := by
  intro a caller child
  have lower := entry.below
  change s.rip.toNat ≤ a.toNat ∧ a.toNat < s.rip.toNat+216 at caller
  change (storeBETarget s.rip).toNat ≤ a.toNat ∧ a.toNat < (storeBETarget s.rip).toNat+31 at child
  unfold storeBETarget at child
  rw [BitVec.toNat_sub_of_le (by change 5696 ≤ s.rip.toNat; omega)] at child
  change s.rip.toNat-5696 ≤ a.toNat ∧ a.toNat < s.rip.toNat-5696+31 at child
  omega

theorem store_return_target {g : Grants} {s : Cpu} (entry : Entry g s) :
    g.executable (sitePC s.rip 43+5#64) ∧ canonical (sitePC s.rip 43+5#64) = true ∧
    ¬(storeCode s).Contains (sitePC s.rip 43+5#64) := by
  have inside := Discv5.Bucket.X86_64.offset_in
    (entry.textValid (callerCode s) (by simp [codeRegions])) (i:=175) (by change 175 < 216; decide)
  have inside' : (callerCode s).Contains (sitePC s.rip 43+5#64) := by
    simpa [sitePC,offsets,BitVec.add_assoc,← BitVec.ofNat_add] using inside
  have grant := entry.textGranted (callerCode s) (by simp [codeRegions]) _ inside'
  exact ⟨grant.1,grant.2,fun hit => caller_store_apart entry _ inside' hit⟩

theorem store_output_piece {s u : Cpu} (sp : u.regs.rsp = s.regs.rsp-80#64)
    (pointer : u.regs.rdi = s.regs.rsp-72#64) :
    Discv5.StoreBE.X86_64.output u =
      Discv5.EntrySet.X86_64.piece (stack s) 88 (u.regs.rdx.toNat) := by
  unfold Discv5.StoreBE.X86_64.output Discv5.EntrySet.X86_64.piece stack
  rw [pointer]
  congr 1
  bv_decide

theorem store_return_piece {s u : Cpu} (sp : u.regs.rsp = s.regs.rsp-80#64) :
    Discv5.StoreBE.X86_64.returnSlot u = Discv5.EntrySet.X86_64.piece (stack s) 80 8 := by
  unfold Discv5.StoreBE.X86_64.returnSlot Discv5.EntrySet.X86_64.piece stack
  rw [sp]
  congr 1
  bv_decide

theorem store_pieces_apart {g : Grants} {s : Cpu} (entry : Entry g s) {n : Nat} :
    (Discv5.EntrySet.X86_64.piece (stack s) 80 8).Disjoint
      (Discv5.EntrySet.X86_64.piece (stack s) 88 n) := by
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

theorem store_separation {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64)
    (pointer : u.regs.rdi = s.regs.rsp-72#64) (width : u.regs.rdx.toNat ≤ 8) :
    Discv5.StoreBE.X86_64.Separation (storeBETarget s.rip) u.regs.rsp u.regs.rdi u.regs.rdx.toNat := by
  have validStack := entry.readValid (stack s) (by simp [readRegions])
  have outputValid : (Discv5.StoreBE.X86_64.output u).Valid := by
    rw [store_output_piece sp pointer]
    apply Discv5.EntrySet.X86_64.piece_valid validStack
    · change 88+u.regs.rdx.toNat ≤ 160; omega
    · change 88 < 160; decide
  have returnValid : (Discv5.StoreBE.X86_64.returnSlot u).Valid := by
    rw [store_return_piece sp]
    exact Discv5.EntrySet.X86_64.piece_valid validStack (by change 80+8 ≤ 160; decide) (by change 80 < 160; decide)
  constructor
  · intro i hi j hj eq
    have codeHit := Discv5.Bucket.X86_64.offset_in (entry.textValid (storeCode s) (by simp [codeRegions])) hj
    have outputHit := Discv5.Bucket.X86_64.offset_in outputValid hi
    have parentHit : (stack s).Contains (u.regs.rdi+BitVec.ofNat 64 i) := by
      apply Discv5.EntrySet.X86_64.piece_subset validStack (off:=88)
        (by change 88+u.regs.rdx.toNat ≤ 160; omega) (by change 88 < 160; decide)
      simpa [← store_output_piece sp pointer,Discv5.StoreBE.X86_64.output] using outputHit
    exact entry.stackApart (storeCode s) (by simp [codeRegions]) _ (eq ▸ parentHit) codeHit
  · intro i hi j hj eq
    have outputHit := Discv5.Bucket.X86_64.offset_in outputValid hi
    have returnHit := Discv5.Bucket.X86_64.offset_in returnValid hj
    apply store_pieces_apart entry (n:=u.regs.rdx.toNat) _
    · simpa [← store_return_piece sp,Discv5.StoreBE.X86_64.returnSlot] using returnHit
    · simpa [← store_output_piece sp pointer,Discv5.StoreBE.X86_64.output,← eq] using outputHit

/-- Store-be's entry conditions follow from the endpoint frame and linked layout. -/
theorem store_child_ready {g : Grants} {s u : Cpu} (entry : Entry g s)
    (frame : ∀ a, ¬(stack s).Contains a → ¬(table s).Contains a → u.mem.read a = s.mem.read a)
    (live : u.ms = none) (pc : u.rip = storeBETarget s.rip)
    (sp : u.regs.rsp = s.regs.rsp-80#64) (pointer : u.regs.rdi = s.regs.rsp-72#64)
    (width : u.regs.rdx.toNat ≤ 8)
    (returns : u.mem.readSize .q u.regs.rsp = sitePC s.rip 43+5#64) :
    Discv5.StoreBE.X86_64.Entry (storeBETarget s.rip) u := by
  have validStack := entry.readValid (stack s) (by simp [readRegions])
  have validCode := entry.textValid (storeCode s) (by simp [codeRegions])
  have spNat : u.regs.rsp.toNat = s.regs.rsp.toNat - 80 := by
    rw [sp,BitVec.toNat_sub_of_le (by change 80 ≤ s.regs.rsp.toNat; have := entry.stackLower; omega)]
    rfl
  have canon (i : Nat) (hi : i < 31) : canonical (storeBETarget s.rip+BitVec.ofNat 64 i) = true := by
    have hit := Discv5.Bucket.X86_64.offset_in validCode hi
    exact (entry.textGranted (storeCode s) (by simp [codeRegions]) _ hit).2
  have ret := store_return_target entry
  refine {
    loaded := store_image_after_first entry frame
    running := live
    atEntry := pc
    length := width
    imageFit := validCode
    outputFit := ?_
    stackFit := ?_
    stackAlignment := ?_
    footprint := store_separation entry sp pointer width
    loopTarget := ?_
    exitTarget := ?_
    continuation := ?_
    returnOutside := ?_ }
  · rw [store_output_piece sp pointer]
    apply Discv5.EntrySet.X86_64.piece_valid validStack
    · change 88+u.regs.rdx.toNat ≤ 160; omega
    · change 88 < 160; decide
  · rw [store_return_piece sp]
    exact Discv5.EntrySet.X86_64.piece_valid validStack (by change 80+8 ≤ 160; decide) (by change 80 < 160; decide)
  · rw [spNat]; have lo := entry.stackLower; have aligned := entry.stackAligned; omega
  · exact canon 8 (by decide)
  · exact canon 30 (by decide)
  · rw [returns]; exact ret.2.1
  · rw [returns]; exact ret.2.2

theorem linked_store_ready {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s)
    (frame : ∀ a, ¬(stack initial).Contains a → ¬(table initial).Contains a →
      s.mem.read a = initial.mem.read a)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8) :
    Discv5.StoreBE.X86_64.Entry (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) := by
  let v := storeSetup initial s
  let u := linked v initial.rip 43 (storeBETarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (store_setup_registers initial s).2.2.2.trans sp
  have uf : ∀ a, ¬(stack initial).Contains a → ¬(table initial).Contains a →
      u.mem.read a = initial.mem.read a := by
    intro a noStack noTable
    change (v.mem.writeN (v.regs.rsp-8#64) (sitePC initial.rip 43+5#64) 8).read a = initial.mem.read a
    rw [Discv5.Bucket.X86_64.writeN_outside]
    · exact frame a noStack noTable
    · intro i hi same
      exact noStack (same.symm ▸ call_slot_in_stack entry vsp i hi)
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,vsp]
    bv_decide
  have ptr : u.regs.rdi = initial.regs.rsp-72#64 := by
    simp [u,linked,v,storeSetup,movePC,Regs.set,sp]
  have uw : u.regs.rdx.toNat ≤ 8 := by
    simpa [u,linked,v,storeSetup,movePC,Regs.set] using width
  apply store_child_ready entry uf ?_ rfl usp ptr uw
  · exact linked_return v initial.rip 43 (storeBETarget initial.rip)
  · simpa [u,linked,v,storeSetup,movePC] using cursor.live

end Discv5.SetEndpoint.X86_64
