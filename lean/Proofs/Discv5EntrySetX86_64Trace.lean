import Proofs.Discv5EntrySetX86_64Logical

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_write_word)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

def reserveEvents (s : Cpu) : List Event :=
  let append := decide (selected s = count s)
  [.caller ⟨sitePC s.rip (capacitySite append),5,some (frame s,8),none⟩,
    marked s.rip (capacityBranch append)] ++
  if selected s = count s then [marked s.rip 39]
  else [.caller ⟨sitePC s.rip 42,4,some (frame s,8),none⟩,
    .caller ⟨sitePC s.rip 43,5,none,some (frame s+8#64,8)⟩] ++
    shiftEvents s (count s) (count s-selected s)

theorem insert_to_count_trace {g : Grants} {s : Cpu} (entry : Entry g s) (checked : CheckedCopy)
    (newKey : (scan (input s).key (oldEntries s)).2 = false) (room : count s < capacity) :
    ∃ u v, Replay s.rip (continuation s) s (entrySearchEvents s) u ∧
      Replay s.rip (continuation s) u (reserveEvents s) v ∧ Cursor s.rip 53 v ∧
      LiveArguments s v ∧ v.regs.r15 = BitVec.ofNat 64 (selected s) ∧
      v.flags.df = false ∧ DataFrame s v.mem ∧
      v.mem.readSize .q (frame s) = BitVec.ofNat 64 (count s) ∧
      ∀ i < 6, v.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]! := by
  obtain ⟨u,search,pc,live,index,args,dir,words,counted,outside⟩ := search_from_entry entry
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
    have trace : Replay s.rip (continuation s) u (reserveEvents s) w := by
      simpa [reserveEvents,append,atEnd,args.sp] using path.append jump
    exact ⟨u,w,search,trace,cw,wa,vi,vdir,datum,counted,words⟩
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
    have trace : Replay s.rip (continuation s) u (reserveEvents s) t := by
      simpa [reserveEvents,append,atEnd,args.sp,va.sp,List.append_assoc] using path.append (begun.append shifted)
    exact ⟨u,t,search,trace,done,ta,ti,td,tf,counter,saved⟩


def countEvents (s : Cpu) : List Event :=
  [.caller ⟨sitePC s.rip 53,4,some (frame s,8),some (frame s,8)⟩,
   .caller ⟨sitePC s.rip 54,4,some (frame s,8),none⟩,
   .caller ⟨sitePC s.rip 55,7,none,some (countAddress s,8)⟩]

theorem count_to_install_trace {g : Grants} {s v : Cpu} (entry : Entry g s) (checked : CheckedCopy)
    (cursor : Cursor s.rip 53 v) (args : LiveArguments s v)
    (index : v.regs.r15 = BitVec.ofNat 64 (selected s)) (direction : v.flags.df = false)
    (datum : DataFrame s v.mem) (saved : ∀ i < 6, v.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]!)
    (counter : v.mem.readSize .q (frame s) = BitVec.ofNat 64 (count s))
    (room : count s < capacity) :
    ∃ t, Replay s.rip (continuation s) v (countEvents s ++ installEvents s (selected s)) t ∧
      t.rip = sitePC s.rip 73 ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ t.regs.rax = 0#64 ∧
      DataFrame s t.mem ∧ t.mem.readSize .q (countAddress s) = BitVec.ofNat 64 (count s+1) ∧
      ∀ i < 6, t.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]! := by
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
  have traced : Replay s.rip (continuation s) v (countEvents s ++ installEvents s (selected s)) t := by
    simpa [countEvents,args.sp,List.append_assoc] using path.append tail
  exact ⟨t,traced,pc,live,sp,code,resultFrame,newCount,kept⟩


def insertionEvents (s : Cpu) : List Event :=
  entrySearchEvents s ++ reserveEvents s ++ countEvents s ++ installEvents s (selected s) ++ finishTrace s

def executionEvents (s : Cpu) : List Event :=
  if (scan (input s).key (oldEntries s)).2 then replaceEvents s
  else if count s < capacity then insertionEvents s else fullEvents s

theorem insertion_trace {g : Grants} {s : Cpu} (entry : Entry g s)
    (newKey : (scan (input s).key (oldEntries s)).2 = false) (room : count s < capacity) :
    ∃ t, Completed s t (insertionEvents s) := by
  obtain ⟨u,v,search,prelude,cursor,args,index,dir,datum,counter,saved⟩ :=
    insert_to_count_trace entry _root_.X86_64.discv5_copy.equal newKey room
  obtain ⟨w,installed,pc,live,sp,code,frame,counted,kept⟩ :=
    count_to_install_trace entry _root_.X86_64.discv5_copy.equal cursor args index dir datum saved counter room
  have ready : Cursor s.rip 73 w := ⟨frame.caller entry,live,pc⟩
  obtain ⟨t,tail,tpc,tlive,tsp,abi,mem,rax⟩ := finish entry ready sp kept (return_word_of_frame entry frame)
  refine ⟨t,?_,tpc,tlive⟩
  simpa only [insertionEvents,List.append_assoc] using search.append (prelude.append (installed.append tail))

theorem every_run_trace {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (done : Completed s t events) : events = executionEvents s := by
  by_cases same : (scan (input s).key (oldEntries s)).2 = true
  · obtain ⟨_,u,_,_,complete,_,_,_,_,_⟩ := replace_run entry _root_.X86_64.discv5_copy.equal same
    have eq := (completed_unique entry done complete).2
    simpa [executionEvents,same] using eq
  · have newKey : (scan (input s).key (oldEntries s)).2 = false := Bool.eq_false_iff.mpr same
    by_cases room : count s < capacity
    · obtain ⟨u,complete⟩ := insertion_trace entry newKey room
      have eq := (completed_unique entry done complete).2
      simpa [executionEvents,newKey,room] using eq
    · have full : count s = capacity := by have bound := entry.countBound; omega
      obtain ⟨u,complete,_,_,_,_⟩ := full_run entry full newKey
      have eq := (completed_unique entry done complete).2
      simpa [executionEvents,newKey,room] using eq

end Discv5.EntrySet.X86_64
