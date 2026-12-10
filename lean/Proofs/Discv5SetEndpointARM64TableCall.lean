import Proofs.Discv5SetEndpointARM64Loans
import Proofs.Discv5SetEndpointTable
import Proofs.Discv5EntrySetARM64Run
import Proofs.Discv5EntrySetARM64Deterministic
import Proofs.Discv5EntrySetARM64Reference
import Equal.Discv5CopyARM64

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.EntrySet.ARM64 (piece piece_valid read_piece write_piece within_piece)
open Discv5.Bucket.ARM64 (offset_in read32_agrees)

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

theorem copy_base (base : Address) :
    Discv5.EntrySet.ARM64.copyPC (entrySetPC base) = base-5760#64 := by
  unfold Discv5.EntrySet.ARM64.copyPC entrySetPC
  rw [BitVec.sub_sub]
  rfl

theorem entry_codes_apart {s : State} (entry : Entry s) : (entryCode s).Disjoint (copyCode s) := by
  intro a caller child
  have lower := entry.below
  change (entrySetPC s.pc).toNat ≤ a.toNat ∧ a.toNat < (entrySetPC s.pc).toNat+324 at caller
  change (Discv5.EntrySet.ARM64.copyPC (entrySetPC s.pc)).toNat ≤ a.toNat ∧
    a.toNat < (Discv5.EntrySet.ARM64.copyPC (entrySetPC s.pc)).toNat+48 at child
  unfold entrySetPC at caller
  rw [copy_base,BitVec.toNat_sub_of_le (by exact lower)] at child
  rw [BitVec.toNat_sub_of_le (by change 656 ≤ s.pc.toNat; omega)] at caller
  change s.pc.toNat-656 ≤ a.toNat ∧ a.toNat < s.pc.toNat-656+324 at caller
  change s.pc.toNat-5760 ≤ a.toNat ∧ a.toNat < s.pc.toNat-5760+48 at child
  omega

theorem Frame.tableImage {s : State} {m : Memory} (frame : Frame s m) (entry : Entry s) :
    Discv5.EntrySet.ARM64.ImageLoaded (entrySetPC s.pc) m := by
  intro i
  obtain ⟨aligned, executable, word⟩ := entry.tableImage i
  refine ⟨aligned,(frame.executable _).trans executable,?_⟩
  apply (read32_agrees (before:=s.mem) ?_).trans word
  intro k fit
  apply frame.stable entry (r:=entryCode s) (by simp [textRegions]) (by simp [textRegions])
  have e : 4*i.val+k < (entryCode s).size := by
    change 4*i.val+k < 324
    have := i.isLt
    omega
  have point := offset_in (entry.codeValid (entryCode s) (by simp [textRegions])) e
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at point
  exact point

theorem Frame.copyImage {s : State} {m : Memory} (frame : Frame s m) (entry : Entry s) :
    Discv5.Copy.ARM64.ImageLoaded (Discv5.EntrySet.ARM64.copyPC (entrySetPC s.pc)) m := by
  intro i
  obtain ⟨aligned, executable, word⟩ := entry.copyImage i
  refine ⟨aligned,(frame.executable _).trans executable,?_⟩
  apply (read32_agrees (before:=s.mem) ?_).trans word
  intro k fit
  apply frame.stable entry (r:=copyCode s) (by simp [textRegions]) (by simp [textRegions])
  have e : 4*i.val+k < (copyCode s).size := by
    change 4*i.val+k < 48
    have := i.isLt
    omega
  have point := offset_in (entry.codeValid (copyCode s) (by simp [textRegions])) e
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at point
  exact point

theorem table_eq {s u : State} (same : u.readReg64 .x0 = s.readReg64 .x0) :
    Discv5.EntrySet.ARM64.table u = table s := by
  simp [table,Discv5.EntrySet.ARM64.table,Discv5.EntrySet.ARM64.countAddress,
    Discv5.EntrySet.ARM64.stateAddress,same]

private theorem list_enrPair_injective : Function.Injective (List.map Discv5.EntrySet.Entry.enrPair) := by
  intro a b eq
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons h a ih =>
    cases b with
    | nil => simp at eq
    | cons k b =>
      simp only [List.map_cons,List.cons.injEq] at eq
      rw [enrPair_injective eq.1,ih eq.2]

theorem entry_update_view {s t : State} (entry : Discv5.EntrySet.ARM64.Entry s)
    (result : Discv5.EntrySet.ARM64.Result s t) :
    let rows := (Discv5.EntrySet.update (Discv5.EntrySet.ARM64.oldEntries s) (Discv5.EntrySet.ARM64.input s)).2
    t.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) = BitVec.ofNat 64 rows.length ∧
      Discv5.EntrySet.ARM64.entries s t.mem rows.length = rows ∧ rows.length ≤ Discv5.EntrySet.capacity ∧
      rows.Pairwise KeyBefore ∧ ∀ row ∈ rows, row.Valid := by
  have size : (Discv5.EntrySet.ARM64.oldEntries s).length = Discv5.EntrySet.ARM64.count s :=
    by simp [Discv5.EntrySet.ARM64.oldEntries,Discv5.EntrySet.ARM64.entries]
  have bound : (Discv5.EntrySet.ARM64.oldEntries s).length ≤ Discv5.EntrySet.capacity := size ▸ entry.countBound
  exact ⟨result.2.1,list_enrPair_injective result.2.2.1,
    update_length bound,update_sorted entry.sorted,update_valid entry.slotsValid (Discv5.EntrySet.ARM64.input_valid entry)⟩


/-- A read-only native child parameter. Its bytes are stable against the
child's table and 96-byte stack writes. -/
structure ChildInput (initial mid : State) (r : Region) : Prop where
  valid : r.Valid
  readable : mid.mem.canRead r.base r.size = true
  privateStack : (piece (stack initial) 0 96).Disjoint r
  table : (table initial).Disjoint r

structure TableReady (initial mid : State) : Prop where
  running : mid.status = .Running
  outerFrame : Frame initial mid.mem
  pc : mid.pc = entrySetPC initial.pc
  sp : mid.sp = localSP initial
  tablePointer : mid.readReg64 .x0 = initial.readReg64 .x0
  link : ∃ i : Site, EntryCall i ∧ mid.readReg64 .lr = sitePC initial.pc i+4
  tableReadable : mid.mem.canRead (table initial).base (table initial).size = true
  stackReadable : mid.mem.canRead (piece (stack initial) 0 96).base 96 = true
  countBound : Discv5.EntrySet.ARM64.count mid ≤ Discv5.EntrySet.capacity
  slotsValid : ∀ e ∈ Discv5.EntrySet.ARM64.oldEntries mid, e.Valid
  sorted : (Discv5.EntrySet.ARM64.oldEntries mid).Pairwise KeyBefore

theorem call_links (base : Address) {i : Site} (which : EntryCall i) :
    sitePC base i+4 = sitePC base 19 ∨ sitePC base i+4 = sitePC base 31 ∨ sitePC base i+4 = sitePC base 50 := by
  rcases which with same | same | same
  · subst i
    exact Or.inl (site_edge base 18 19 4#64 (by decide))
  · subst i
    exact Or.inr (Or.inl (site_edge base 30 31 4#64 (by decide)))
  · subst i
    exact Or.inr (Or.inr (site_edge base 49 50 4#64 (by decide)))

theorem call_link_pc {s : State} (entry : Entry s) {i : Site} (which : EntryCall i) :
    let link := sitePC s.pc i+4
    link.toNat%4 = 0 ∧ s.mem.canExec link 4 = true ∧
      ¬ (entryCode s).Contains link ∧ ¬ (copyCode s).Contains link ∧
      (∀ k < 4, (callerCode s).Contains (link+BitVec.ofNat 64 k)) := by
  have above := entry.below
  obtain ⟨text⟩ : Nonempty ((callerCode s).Valid) :=
    ⟨entry.codeValid (callerCode s) (by simp [textRegions])⟩
  have bound : s.pc.toNat+236 ≤ 2^64 := text
  have inside (j : Site) (k : Nat) (fit : k < 4) : (callerCode s).Contains (sitePC s.pc j+BitVec.ofNat 64 k) := by
    unfold sitePC
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_in text (by change 4*j.val+k<236; have := j.isLt; omega)
  have linkNat (j : Site) : (sitePC s.pc j).toNat = s.pc.toNat+4*j.val := by
    have fit := j.isLt
    unfold sitePC
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*j.val<2^64),
      Nat.mod_eq_of_lt (by omega : s.pc.toNat+4*j.val<2^64)]
  have clear (j : Site) : ¬ (entryCode s).Contains (sitePC s.pc j) ∧ ¬ (copyCode s).Contains (sitePC s.pc j) := by
    constructor
    · intro a
      change (entrySetPC s.pc).toNat ≤ _ ∧ (sitePC s.pc j).toNat < (entrySetPC s.pc).toNat+324 at a
      unfold entrySetPC at a
      rw [linkNat,BitVec.toNat_sub_of_le (by change 656 ≤ s.pc.toNat; omega)] at a
      change s.pc.toNat-656 ≤ _ ∧ s.pc.toNat+4*j.val < s.pc.toNat-656+324 at a
      omega
    · intro a
      change (Discv5.EntrySet.ARM64.copyPC (entrySetPC s.pc)).toNat ≤ _ ∧
        (sitePC s.pc j).toNat < (Discv5.EntrySet.ARM64.copyPC (entrySetPC s.pc)).toNat+48 at a
      rw [linkNat,copy_base,BitVec.toNat_sub_of_le above] at a
      change s.pc.toNat-5760 ≤ _ ∧ s.pc.toNat+4*j.val < s.pc.toNat-5760+48 at a
      omega
  have after (j : Site) : (sitePC s.pc j).toNat%4 = 0 ∧ s.mem.canExec (sitePC s.pc j) 4 = true ∧
      ¬(entryCode s).Contains (sitePC s.pc j) ∧ ¬(copyCode s).Contains (sitePC s.pc j) ∧
      (∀ k < 4, (callerCode s).Contains (sitePC s.pc j+BitVec.ofNat 64 k)) :=
    ⟨(entry.callerImage j).1,(entry.callerImage j).2.1,(clear j).1,(clear j).2,inside j⟩
  rcases call_links s.pc which with one | two | three
  · rw [one]
    exact after 19
  · rw [two]
    exact after 31
  · rw [three]
    exact after 50

theorem table_entry_for {s u : State} (entry : Entry s) (ready : TableReady s u)
    (key : ChildInput s u (Discv5.EntrySet.ARM64.keyLoan u))
    (value : ChildInput s u (Discv5.EntrySet.ARM64.valueLoan u))
    (keySize : 0 < Discv5.EntrySet.ARM64.keyLength u ∧ Discv5.EntrySet.ARM64.keyLength u ≤ Discv5.EntrySet.keyCapacity)
    (valueSize : Discv5.EntrySet.ARM64.valueLength u ≤ Discv5.EntrySet.valueCapacity) :
    Discv5.EntrySet.ARM64.Entry u := by
  open Discv5.EntrySet.ARM64 in
  have stackEq := child_stack_eq ready.sp
  have codeEq : Discv5.EntrySet.ARM64.code u = entryCode s := by simp [Discv5.EntrySet.ARM64.code,entryCode,ready.pc]
  have copyEq : Discv5.EntrySet.ARM64.copyCode u = copyCode s := by
    simp [Discv5.EntrySet.ARM64.copyCode,SetEndpoint.ARM64.copyCode,ready.pc]
  have tableEq := table_eq ready.tablePointer
  have childStack : ∀ a, (piece (stack s) 0 96).Contains a → (stack s).Contains a := by
    intro a h
    change ((stack s).base+0#64).toNat ≤ a.toNat ∧ a.toNat < ((stack s).base+0#64).toNat+96 at h
    rw [BitVec.add_zero] at h
    exact ⟨h.1,Nat.lt_of_lt_of_le h.2 (by change (stack s).base.toNat+96 ≤ (stack s).base.toNat+208; omega)⟩
  obtain ⟨i,which,link⟩ := ready.link
  have returnInfo := call_link_pc entry which
  rw [← link] at returnInfo
  have below := entry.below
  refine {
    running := ready.running
    callerImage := ready.pc.symm ▸ ready.outerFrame.tableImage entry
    copyImage := ready.pc.symm ▸ ready.outerFrame.copyImage entry
    below := ?_
    codeValid := ?_
    codeDisjoint := by rw [codeEq,copyEq]; exact entry_codes_apart entry
    spAligned := ready.sp.symm ▸ local_aligned entry
    stackLower := ?_
    stateValid := ?_
    stateAligned := ?_
    keySize, valueSize
    countBound := ready.countBound
    slotsValid := ready.slotsValid
    sorted := ready.sorted
    readValid := ?_
    readGrant := ?_
    writeGrant := ?_
    stackApart := ?_
    tableApart := ?_
    returnAligned := returnInfo.1
    returnExec := (ready.outerFrame.executable _).trans returnInfo.2.1
    returnOutside := ?_
    returnPreserved := ?_ }
  · rw [ready.pc,entrySetPC,BitVec.toNat_sub_of_le (by change 656 ≤ s.pc.toNat; omega)]
    change 5104 ≤ s.pc.toNat-656
    omega
  · intro r hr
    simp only [Discv5.EntrySet.ARM64.textRegions,codeEq,copyEq,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl <;> exact entry.codeValid _ (by simp [textRegions])
  · rw [ready.sp,localSP,BitVec.toNat_sub_of_le (by have := entry.stackLower; change 112 ≤ s.sp.toNat; omega)]
    have bound := entry.stackLower
    change 96 ≤ s.sp.toNat-112
    omega
  · simpa only [Discv5.EntrySet.ARM64.stateAddress,ready.tablePointer] using entry.stateValid
  · simpa only [Discv5.EntrySet.ARM64.stateAddress,ready.tablePointer] using entry.stateAligned
  · intro r hr
    simp only [Discv5.EntrySet.ARM64.readRegions,stackEq,tableEq,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact piece_valid _ (stack_valid entry) (by change 0+96 ≤ 208; decide) (by change 0<208; decide)
    · exact entry.readValid _ (by simp [readRegions])
    · exact key.valid
    · exact value.valid
  · intro r hr
    simp only [Discv5.EntrySet.ARM64.readRegions,stackEq,tableEq,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ready.stackReadable
    · exact ready.tableReadable
    · exact key.readable
    · exact value.readable
  · intro r hr
    simp only [Discv5.EntrySet.ARM64.writeRegions,stackEq,tableEq,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl
    · rw [ready.outerFrame.writable]
      exact write_piece _ _ (by change 0+96 ≤ 208; decide) (entry.writeGrant (stack s) (by simp [writeRegions]))
    · rw [ready.outerFrame.writable]
      exact entry.writeGrant _ (by simp [writeRegions])
  · intro r hr
    simp only [stackEq,tableEq,codeEq,copyEq,List.mem_cons,List.mem_nil_iff,or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact fun a h => entry.stackApart (table s) (by simp) a (childStack a h)
    · exact key.privateStack
    · exact value.privateStack
    · exact fun a h => entry.stackApart (entryCode s) (by simp [textRegions]) a (childStack a h)
    · exact fun a h => entry.stackApart (copyCode s) (by simp [textRegions]) a (childStack a h)
  · intro r hr
    simp only [tableEq,codeEq,copyEq,List.mem_cons,List.mem_nil_iff,or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl
    · exact key.table
    · exact value.table
    · exact entry.tableApart (entryCode s) (by simp [textRegions])
    · exact entry.tableApart (copyCode s) (by simp [textRegions])
  · intro r hr
    simp only [Discv5.EntrySet.ARM64.textRegions,codeEq,copyEq,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl
    · exact returnInfo.2.2.1
    · exact returnInfo.2.2.2.1
  · intro r hr k fit inside
    have withinText := returnInfo.2.2.2.2 k fit
    simp only [Discv5.EntrySet.ARM64.writeRegions,stackEq,tableEq,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl
    · exact entry.stackApart (callerCode s) (by simp [textRegions]) _ (childStack _ inside) withinText
    · exact entry.tableApart (callerCode s) (by simp [textRegions]) _ inside withinText


theorem call_table_with_reads {initial s : State}
    (checked : Equal Discv5.EntrySet.ARM64.requirements) {i : Site}
    (which : EntryCall i) (pc : s.pc = entrySetPC initial.pc)
    (link : Discv5.EntrySet.ARM64.continuation s = sitePC initial.pc i+4)
    (ready : Discv5.EntrySet.ARM64.Entry s) :
    ∃ t child,
      Replay initial.pc (continuation initial) s (child.map Event.entrySet) t ∧
      Discv5.EntrySet.ARM64.Completed s t child ∧
      Discv5.EntrySet.ARM64.Result s t ∧ child.length ≤ 6500 ∧
      Discv5.EntrySet.ARM64.DataFrame s t.mem ∧
      t.sp = s.sp ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨t,child,replay,done,result,bound⟩ := complete_table_call checked which pc link ready
  obtain ⟨u,witness,run⟩ := Discv5.EntrySet.ARM64.executed ARM64.discv5_copy.equal ready
  have same := Discv5.EntrySet.ARM64.completed_unique ready run.completed done
  have reads : Discv5.EntrySet.ARM64.DataFrame s t.mem := same.1 ▸ run.frame
  have abi := checked.abi s t child ready done
  exact ⟨t,child,replay,done,result,bound,reads,abi.2.2.1,abi.2.2.2⟩


theorem piece_contains {r : Region} (valid : r.Valid) {off width : Nat} (fit : off+width ≤ r.size)
    {a : Address} (within : (piece r off width).Contains a) : r.Contains a := by
  have val : r.base.toNat+r.size ≤ 2^64 := valid
  change (r.base+BitVec.ofNat 64 off).toNat ≤ a.toNat ∧
    a.toNat < (r.base+BitVec.ofNat 64 off).toNat + width at within
  have nonzero : 0 < width := by omega
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off<2^64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat+off<2^64)] at within
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat+r.size
  omega

theorem external_input {s u : State} (entry : Entry s) (frame : Frame s u.mem)
    (r : Region) (stableStack : r ∈ [table s,endpointRegion s] ++ textRegions s ++ literals s)
    (stableTable : r ∈ [endpointRegion s] ++ textRegions s ++ literals s)
    (read : r ∈ readRegions s) : ChildInput s u r := by
  have valid := entry.readValid r read
  refine ⟨valid,?_,?_,entry.tableApart r stableTable⟩
  · rw [frame.readable_on]
    · exact entry.readGrant _ read
    · intro i hi
      exact frame.stable entry stableStack stableTable (offset_in valid hi)
  · intro a h b
    exact entry.stackApart r stableStack a (piece_contains (stack_valid entry) (by change 0+96 ≤ 208; decide) h) b

theorem endpoint_input {s u : State} (entry : Entry s) (frame : Frame s u.mem) (width : Nat)
    (fit : 16+width ≤ 32) : ChildInput s u (piece (endpointRegion s) 16 width) := by
  have outer := external_input (u:=u) entry frame (endpointRegion s) (by simp) (by simp) (by simp [readRegions])
  refine ⟨piece_valid _ outer.valid fit (by change 16<32; decide),read_piece _ _ fit outer.readable,?_,?_⟩
  · intro a child within
    exact outer.privateStack a child (piece_contains outer.valid fit within)
  · intro a table within
    exact outer.table a table (piece_contains outer.valid fit within)

end Discv5.SetEndpoint.ARM64
