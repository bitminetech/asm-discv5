import Proofs.Discv5EntrySetX86_64ScanInput
import Proofs.Discv5EntrySetX86_64Install

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)
open Discv5.ENRTextDecode.X86_64 (word_read_unchanged)

set_option maxRecDepth 7000
set_option maxHeartbeats 5000000

def prologueEvents (s : Cpu) : List Event :=
  saveTrace s 6 ++ [marked s.rip 6] ++ ([7,8,9,10,11].map (marked s.rip))

theorem prologue {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t, Replay s.rip (continuation s) s (prologueEvents s) t ∧
      Cursor s.rip 12 t ∧ LiveArguments s t ∧ t.flags.df = false ∧
      (∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a) ∧
      ∀ i < 6, t.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]! := by
  obtain ⟨u,head,cu,saved⟩ := save_prefix entry 6 (by decide)
  let v := reserve s.rip u
  have cv : Cursor s.rip 7 v := ⟨cu.loaded,cu.live,rfl⟩
  have reservation := reserve_at entry cu
  let t := arranged s.rip v
  have path := arrange entry cv
  have cr : Cursor s.rip 12 t := ⟨cu.loaded,cu.live,rfl⟩
  have args : LiveArguments s t := by
    constructor <;> simp [t,arranged,v,reserve,movePC,saved.regs,Regs.set,
      frame,stateAddress,keyLoan,valueLoan]
    rw [BitVec.sub_sub]
    rfl
  have direction : t.flags.df = false := by
    change (Flags.sub .q u.regs.rsp 24 u.flags).df = false
    simpa [Flags.sub,saved.flags] using entry.directionClear
  exact ⟨t,by simpa only [prologueEvents,List.append_assoc] using head.append (reservation.append path),
    cr,args,direction,saved.outside,saved.words⟩

def searchStart (initial s : Cpu) : Cpu :=
  let ct := s.mem.readSize .q (countAddress initial)
  let a := movePC s .rax ct (sitePC initial.rip 13)
  let b := {a with rip := sitePC initial.rip 14, mem := s.mem.writeN (frame initial) ct 8}
  zeroed initial.rip 15 b .r15

def searchEvents (s : Cpu) : List Event :=
  [.caller ⟨sitePC s.rip 12,7,some (countAddress s,8),none⟩,
   .caller ⟨sitePC s.rip 13,4,none,some (frame s,8)⟩,marked s.rip 14]

theorem workspace_saved_apart {g : Grants} {s : Cpu} (entry : Entry g s)
    {off i a b : Nat} (fit : off + 8 ≤ 24) (hi : i < 6) (ha : a < 8) (hb : b < 8) :
    saveAddress s i + BitVec.ofNat 64 a ≠ frame s + BitVec.ofNat 64 off + BitVec.ofNat 64 b := by
  have lower := entry.stackLower
  have upper := entry.stackUpper
  intro same
  have address := congrArg BitVec.toNat same
  simp only [saveAddress,frame,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at address
  omega

theorem start_search {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 12 s) (args : LiveArguments initial s)
    (direction : s.flags.df = false)
    (outside : ∀ a, ¬(stack initial).Contains a → s.mem.read a = initial.mem.read a)
    (saved : ∀ i < 6, s.mem.readN (saveAddress initial i) 8 = initial.regs.get saves[i]!) :
    ∃ data : TableInput initial (searchStart initial s).mem,
      data.expected = oldEntries initial ∧
      Replay initial.rip (continuation initial) s (searchEvents initial) (searchStart initial s) ∧
      TableCursor data (searchStart initial s) 0 ∧
      LiveArguments initial (searchStart initial s) ∧ (searchStart initial s).flags.df = false ∧
      (∀ i < 6, (searchStart initial s).mem.readN (saveAddress initial i) 8 = initial.regs.get saves[i]!) ∧
      ∀ a, ¬(stack initial).Contains a → (searchStart initial s).mem.read a = initial.mem.read a := by
  have span := workspace_span entry (off:=0) (width:=8) (by decide)
  have span' : Span (stack initial) (frame initial) 8 := by simpa using span
  have datum : DataFrame initial s.mem := ⟨fun a hs _ => outside a hs⟩
  have stored : DataFrame initial (searchStart initial s).mem :=
    datum.store _ _ 8 (.inl span')
  have cnt : s.mem.readSize .q (countAddress initial) = initial.mem.readSize .q (countAddress initial) :=
    count_of_stack_frame entry outside
  have retained : ∀ a, ¬(stack initial).Contains a →
      (searchStart initial s).mem.read a = initial.mem.read a := by
    intro a h
    change (s.mem.writeN (frame initial) (s.mem.readSize .q (countAddress initial)) 8).read a = _
    rw [writeN_outside, outside a h]
    intro j hj equal
    exact h (equal.symm ▸ span' j hj)
  let data := table_input_of_stack_frame entry retained
  have path := count_elements entry cursor args.state args.sp (stored.caller entry)
  have live : LiveArguments initial (searchStart initial s) := by
    rcases args with ⟨sp,state,key,keyLen,value,valLen⟩
    exact ⟨sp,state,key,keyLen,value,valLen⟩
  have ready : TableCursor data (searchStart initial s) 0 := by
    refine ⟨⟨stored.caller entry,cursor.live,rfl⟩,rfl,live.state,live.sp,rfl,?_,live.key,?_⟩
    · change (s.mem.writeN (frame initial) (s.mem.readSize .q (countAddress initial)) 8).readSize .q s.regs.rsp = _
      rw [args.sp]
      change (s.mem.writeSize .q (frame initial) (s.mem.readSize .q (countAddress initial))).readSize .q (frame initial) = _
      rw [read_write_word,cnt]
      simp [count,BitVec.ofNat_toNat]
    · simpa [keyLength] using live.keyLen
  have dir : (searchStart initial s).flags.df = false := by
    simpa [searchStart,zeroed,Flags.logic] using direction
  have words : ∀ i < 6, (searchStart initial s).mem.readN (saveAddress initial i) 8 = initial.regs.get saves[i]! := by
    intro i hi
    change (s.mem.writeN (frame initial) (s.mem.readSize .q (countAddress initial)) 8).readN (saveAddress initial i) 8 = _
    exact (word_read_unchanged (fun a ha b hb => by
      simpa using workspace_saved_apart entry (off:=0) (by decide) hi ha hb)).trans (saved i hi)
  exact ⟨data,rfl,path,ready,live,dir,words,retained⟩

end Discv5.EntrySet.X86_64
