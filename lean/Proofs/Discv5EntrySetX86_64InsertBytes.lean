import Proofs.Discv5EntrySetX86_64ShiftBytes

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem insert_to_count_bytes {g : Grants} {s : Cpu} (entry : Entry g s) (checked : CheckedCopy)
    (newKey : (scan (input s).key (oldEntries s)).2 = false) (room : count s < capacity) :
    ∃ u v events, Replay s.rip (continuation s) s (entrySearchEvents s) u ∧
      Replay s.rip (continuation s) u events v ∧ Cursor s.rip 53 v ∧
      LiveArguments s v ∧ v.regs.r15 = BitVec.ofNat 64 (selected s) ∧
      v.flags.df = false ∧ DataFrame s v.mem ∧
      v.mem.readSize .q (frame s) = BitVec.ofNat 64 (count s) ∧
      (∀ i < 6, v.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]!) ∧
      ∀ i off, i < capacity → off < slotSize →
        slotByte s v.mem i off = if selected s < i ∧ i ≤ count s then
          slotByte s s.mem (i-1) off else slotByte s s.mem i off := by
  obtain ⟨u,search,pc,live,index,args,dir,words,counted,outside⟩ := search_from_entry entry
  have searchSlot (i off : Nat) (fit : i < capacity) (inside : off < slotSize) :
      slotByte s u.mem i off = slotByte s s.mem i off := by
    unfold slotByte
    rw [outside]
    intro stackHit
    have hit := slot_byte_inside entry fit inside
    have tableHit := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide) _ hit
    exact entry.stackApart (table s) (by simp) _ stackHit tableHit
  let append := decide (selected s = count s)
  have datum : DataFrame s u.mem := ⟨fun a hs _ => outside a hs⟩
  have start : Cursor s.rip (capacitySite append) u := by
    refine ⟨datum.caller entry,live,?_⟩
    by_cases atEnd : selected s = count s
    · simp [searchExit,selected,newKey,append,capacitySite] at pc ⊢
      exact pc
    · simp [searchExit,selected,newKey,append,capacitySite] at pc ⊢
      exact pc
  have below : ¬ 16#64 ≤ u.mem.readSize .q u.regs.rsp := by
    rw [args.sp,counted]
    change ¬16 ≤ (count s)%2^64
    have limit : capacity = 16 := rfl
    rw [Nat.mod_eq_of_lt (by omega : count s < 2^64)]
    omega
  let v := capacityChoice s.rip u append
  have path := capacity_check entry append start
  have atResume : v.rip = sitePC s.rip (capacityResume append) := by simp [v,capacityChoice,below]
  have va : LiveArguments s v := by
    rcases args with ⟨sp,state,key,keyLen,value,valLen⟩
    exact ⟨sp,state,key,keyLen,value,valLen⟩
  have vdir : v.flags.df = false := by simpa [v,capacityChoice,Flags.sub] using dir
  have vi : v.regs.r15 = BitVec.ofNat 64 (selected s) := index
  have vcount : v.mem.readSize .q v.regs.rsp = BitVec.ofNat 64 (count s) := by
    change u.mem.readSize .q u.regs.rsp = _
    rw [args.sp,counted]
  have vc : Cursor s.rip (capacityResume append) v := ⟨datum.caller entry,live,atResume⟩
  by_cases atEnd : selected s = count s
  · have branch : append = true := by simp [append,atEnd]
    have c39 : Cursor s.rip 39 v := by simpa [branch,capacityResume] using vc
    let w := v.setRip (sitePC s.rip 53)
    have jump := jump_at (j:=53) entry c39 62#64 rfl (by decide)
    have cw : Cursor s.rip 53 w := ⟨datum.caller entry,live,rfl⟩
    have wa : LiveArguments s w := by
      rcases va with ⟨sp,state,key,keyLen,value,valLen⟩
      exact ⟨sp,state,key,keyLen,value,valLen⟩
    refine ⟨u,w,_,search,path.append jump,cw,wa,vi,vdir,datum,counted,words,?_⟩
    intro i off fit inside
    have notShift : ¬ (selected s < i ∧ i ≤ count s) := by omega
    rw [if_neg notShift]
    exact searchSlot i off fit inside
  · have branch : append = false := by simp [append,atEnd]
    have c42 : Cursor s.rip 42 v := by simpa [branch,capacityResume] using vc
    let w := shiftStarted s v
    have begun := start_shift entry c42
    have work : Span (stack s) (frame s+8#64) 8 := by
      simpa using workspace_span entry (off:=8) (width:=8) (by decide)
    have wf : DataFrame s w.mem := datum.store _ _ 8 (.inl (by simpa [va.sp] using work))
    have wa : LiveArguments s w := by
      rcases va with ⟨sp,state,key,keyLen,value,valLen⟩
      exact ⟨sp,state,key,keyLen,value,valLen⟩
    have top : w.mem.readSize .q (w.regs.rsp+8#64) = BitVec.ofNat 64 (count s) := by
      change (v.mem.writeSize .q (v.regs.rsp+8#64) (v.mem.readSize .q v.regs.rsp)).readSize .q (v.regs.rsp+8#64) = _
      rw [read_write_word,vcount]
    have wc : ShiftCursor s w (selected s) (count s) :=
      ⟨⟨wf.caller entry,live,rfl⟩,wf,wa,vi,top,vdir⟩
    obtain ⟨t,shifted,done,ta,tf,ti,td,tmem⟩ :=
      shift_all entry checked wc (selected_bound s) room (count s-selected s) rfl
    have saved : ∀ i < 6, t.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]! := by
      intro i hi
      rw [tmem,shifted_saved entry w.mem room hi]
      change (v.mem.writeN (v.regs.rsp+8#64) (v.mem.readSize .q v.regs.rsp) 8).readN _ 8 = _
      rw [show v.regs.rsp = frame s from va.sp]
      have unchanged : (v.mem.writeN (frame s+8#64) (v.mem.readSize .q v.regs.rsp) 8).readN (saveAddress s i) 8 =
          v.mem.readN (saveAddress s i) 8 := Discv5.ENRTextDecode.X86_64.word_read_unchanged
        (fun a ha b hb => workspace_saved_apart entry (off:=8) (by decide) hi ha hb)
      rw [va.sp] at unchanged
      rw [unchanged]
      change u.mem.readN (saveAddress s i) 8 = _
      exact words i hi
    have counter : t.mem.readSize .q (frame s) = BitVec.ofNat 64 (count s) := by
      rw [tmem,shifted_workspace entry w.mem room]
      change (v.mem.writeN (v.regs.rsp+8#64) (v.mem.readSize .q v.regs.rsp) 8).readN (frame s) 8 = _
      rw [va.sp]
      have unchanged : (v.mem.writeN (frame s+8#64) (v.mem.readSize .q (frame s)) 8).readN (frame s) 8 =
          v.mem.readN (frame s) 8 := Discv5.ENRTextDecode.X86_64.word_read_unchanged
        (fun a ha b hb => by simpa using workspace_apart s ha hb)
      rw [unchanged]
      exact counted
    refine ⟨u,t,_,search,path.append (begun.append shifted),done,ta,ti,td,tf,counter,saved,?_⟩
    intro i off fit inside
    rw [tmem,shifted_bytes entry w.mem fit room inside (count s-selected s) (by omega)]
    have indexBound := selected_bound s
    have sub : count s - (count s-selected s) = selected s := by omega
    rw [sub]
    split
    · apply (slot_stack_store entry v.mem (i:=i-1) (by omega) inside _ _ _ (by simpa [va.sp] using work)).trans
      exact searchSlot (i-1) off (by omega) inside
    · apply (slot_stack_store entry v.mem fit inside _ _ _ (by simpa [va.sp] using work)).trans
      exact searchSlot i off fit inside


theorem count_committed_slot {g : Grants} {s v : Cpu} (entry : Entry g s)
    (args : LiveArguments s v) {i off : Nat} (fit : i < capacity) (inside : off < slotSize) :
    slotByte s (countCommitted s v).mem i off = slotByte s v.mem i off := by
  have ws : Span (stack s) (frame s) 8 := by simpa using workspace_span entry (off:=0) (by decide)
  change UInt8.ofBitVec ((((v.mem.writeN (v.regs.rsp+0#64) _ 8).writeN (countAddress s) _ 8)).read
    (slotAddress s i+BitVec.ofNat 64 off)) = _
  rw [writeN_outside]
  · simpa only [slotByte,args.sp,BitVec.add_zero] using slot_stack_store entry v.mem fit inside (frame s)
      (v.mem.readSize .q (frame s)+1#64) 8 ws
  · intro a ha eq
    exact count_slot_apart entry fit ha inside eq.symm

theorem count_to_install_bytes {g : Grants} {s v : Cpu} (entry : Entry g s) (checked : CheckedCopy)
    (cursor : Cursor s.rip 53 v) (args : LiveArguments s v)
    (index : v.regs.r15 = BitVec.ofNat 64 (selected s)) (direction : v.flags.df = false)
    (datum : DataFrame s v.mem) (saved : ∀ i < 6, v.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]!)
    (counter : v.mem.readSize .q (frame s) = BitVec.ofNat 64 (count s))
    (room : count s < capacity) :
    ∃ t events, Replay s.rip (continuation s) v events t ∧
      t.rip = sitePC s.rip 73 ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ t.regs.rax = 0#64 ∧
      DataFrame s t.mem ∧ t.mem.readSize .q (countAddress s) = BitVec.ofNat 64 (count s+1) ∧
      (∀ i < 6, t.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]!) ∧
      ∀ i off, i < capacity → off < slotSize →
        slotByte s t.mem i off = if i = selected s then
          overwriteByte (input s) (slotByte s v.mem i) off else slotByte s v.mem i off := by
  let w := countCommitted s v
  have path := commit_count entry cursor datum args
  have workspace : Span (stack s) v.regs.rsp 8 := by
    rw [args.sp]
    simpa using workspace_span entry (off:=0) (width:=8) (by decide)
  have tableSpan : Span (table s) (countAddress s) 8 := by
    intro i hi
    exact offset_in (entry.readValid (table s) (by simp [readRegions])) (by
      change i < 8+capacity*slotSize
      omega)
  have frame : DataFrame s w.mem := by
    change DataFrame s ((v.mem.writeN (v.regs.rsp+0#64) _ 8).writeN (countAddress s) _ 8)
    apply DataFrame.store
    · exact datum.store _ _ 8 (.inl (by simpa using workspace))
    · exact .inr tableSpan
  have c : Cursor s.rip 56 w := ⟨frame.caller entry,cursor.live,rfl⟩
  have wa : LiveArguments s w := by
    rcases args with ⟨sp,state,key,keyLen,value,valLen⟩
    exact ⟨sp,state,key,keyLen,value,valLen⟩
  have wi : w.regs.r15 = BitVec.ofNat 64 (selected s) := index
  have wd : w.flags.df = false := by
    change (Flags.inc .q (v.mem.readSize .q (v.regs.rsp+0#64)) v.flags).df = false
    simpa [Flags.inc] using direction
  have fit : selected s < capacity := Nat.lt_of_le_of_lt (selected_bound s) room
  obtain ⟨t,tail,pc,live,sp,code,mem,resultFrame⟩ := install_run entry checked frame c wa fit wi wd
  have kept : ∀ i < 6, t.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]! := by
    intro i hi
    rw [mem,sample_write_saved entry fit false hi,sample_write_saved entry fit true hi,
      length_write_saved entry fit hi,count_committed_saved entry args hi]
    exact saved i hi
  have newCount : t.mem.readSize .q (countAddress s) = BitVec.ofNat 64 (count s+1) := by
    rw [mem,sample_write_count entry _ fit false,sample_write_count entry _ fit true,
      length_write_count entry _ fit]
    change (((v.mem.writeSize .q (v.regs.rsp+0#64) (v.mem.readSize .q (v.regs.rsp+0#64)+1#64)).writeSize .q
      (countAddress s) ((v.mem.writeSize .q (v.regs.rsp+0#64) (v.mem.readSize .q (v.regs.rsp+0#64)+1#64)).readSize .q v.regs.rsp)).readSize .q (countAddress s)) = _
    rw [read_write_word,args.sp,BitVec.add_zero,read_write_word,counter,BitVec.ofNat_add]
  refine ⟨t,_,path.append tail,pc,live,sp,code,resultFrame,newCount,kept,?_⟩
  intro i off ifit inside
  by_cases same : i = selected s
  · subst i
    rw [if_pos rfl,mem,install_here entry _ frame fit inside]
    have before : slotByte s w.mem (selected s) off = slotByte s v.mem (selected s) off :=
      count_committed_slot entry args fit inside
    unfold overwriteByte
    split <;> simp_all
  · rw [if_neg same,mem]
    unfold slotByte
    rw [sample_write_other entry _ ifit fit same inside false,
      sample_write_other entry _ ifit fit same inside true,
      length_write_other entry _ ifit fit same inside]
    exact count_committed_slot entry args ifit inside


/-- Every completed insertion has the reference byte effect over the whole table. -/
theorem insertion_slot_bytes {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (newKey : (scan (input s).key (oldEntries s)).2 = false)
    (room : count s < capacity) (done : Completed s t events) {i off : Nat}
    (fit : i < capacity) (inside : off < slotSize) :
    slotByte s t.mem i off = outputByte (.inserted (selected s)) (input s)
      (slotByte s s.mem) (count s) i off := by
  obtain ⟨u,v,head,search,prelude,cursor,args,index,dir,datum,counter,saved,shifted⟩ :=
    insert_to_count_bytes entry _root_.X86_64.discv5_copy.equal newKey room
  obtain ⟨w,tail,installed,pc,live,sp,code,frame,newCount,kept,bytes⟩ :=
    count_to_install_bytes entry _root_.X86_64.discv5_copy.equal cursor args index dir datum saved counter room
  have ready : Cursor s.rip 73 w := ⟨frame.caller entry,live,pc⟩
  obtain ⟨z,final,zpc,zlive,zsp,abi,mem,rax⟩ := finish entry ready sp kept (return_word_of_frame entry frame)
  have complete : Completed s z (entrySearchEvents s++head++tail++finishTrace s) :=
    ⟨by simpa only [List.append_assoc] using search.append (prelude.append (installed.append final)),zpc,zlive⟩
  obtain ⟨rfl,_⟩ := completed_unique entry done complete
  rw [mem,bytes i off fit inside]
  simp only [outputByte]
  by_cases same : i = selected s
  · subst i
    simp only [if_true]
    have old := shifted (selected s) off fit inside
    have no : ¬ (selected s < selected s ∧ selected s ≤ count s) := by omega
    rw [if_neg no] at old
    unfold overwriteByte
    split <;> simp_all
  · simp only [if_neg same]
    exact shifted i off fit inside

theorem every_run_slot_bytes {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (done : Completed s t events) {i off : Nat}
    (fit : i < capacity) (inside : off < slotSize) :
    slotByte s t.mem i off = outputByte (decideUpdate (oldEntries s) (input s).key) (input s)
      (slotByte s s.mem) (count s) i off := by
  rw [outcome_native]
  by_cases same : (scan (input s).key (oldEntries s)).2 = true
  · simp only [same,if_true,outputByte]
    by_cases chosen : i = selected s
    · subst i
      simpa using replacement_selected_slot entry same done inside
    · simp only [if_neg chosen]
      exact replacement_other_slot entry same done fit inside chosen
  · have newKey : (scan (input s).key (oldEntries s)).2 = false := Bool.eq_false_iff.mpr same
    by_cases room : count s < capacity
    · simpa [newKey,room] using insertion_slot_bytes entry newKey room done fit inside
    · have full : count s = capacity := by have bound := entry.countBound; omega
      simp only [newKey,Bool.false_eq_true,if_false,if_neg room,outputByte]
      have outside := (every_full_run_rolls_back entry full newKey done).2.1
      unfold slotByte
      rw [outside]
      intro stackHit
      have hit := slot_byte_inside entry fit inside
      have tableHit := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide) _ hit
      exact entry.stackApart (table s) (by simp) _ stackHit tableHit

end Discv5.EntrySet.X86_64
