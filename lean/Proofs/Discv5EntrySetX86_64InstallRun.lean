import Proofs.Discv5EntrySetX86_64Status

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (readBytes readBytes_length)
open Discv5.Bucket.X86_64 (read_write_word)
open Discv5.ENRTextDecode.X86_64 (word_read_unchanged)

set_option maxHeartbeats 500000
set_option maxRecDepth 6000

def leafPayloadEvents (initial : Cpu) (i : Nat) (key : Bool) : List Event :=
  let src := inputRegion initial key
  let dst := slotAddress initial i + BitVec.ofNat 64 (writeIndex key)
  ([payloadFirst key,payloadSecond key,payloadThird key].map (marked initial.rip)) ++
    .caller ⟨sitePC initial.rip (payloadCall key),5,none,some ((stack initial).base,8)⟩ ::
      (Discv5.Copy.X86_64.callTrace (copyTarget initial.rip) dst src.base (stack initial).base src.size).map Event.copy

def installEvents (initial : Cpu) (i : Nat) : List Event :=
  installPrefixEvents initial i ++ leafPayloadEvents initial i true ++
  [.caller ⟨sitePC initial.rip 65,5,some (frame initial+16#64,8),none⟩] ++
  leafPayloadEvents initial i false ++ [marked initial.rip 70,marked initial.rip 71]

theorem workspace_installed {g : Grants} {initial : Cpu} (entry : Entry g initial) (m : Mem)
    {i : Nat} (fit : i < capacity) :
    (lengthWritten initial i m).readSize .q (frame initial+16#64) = slotAddress initial i := by
  let addr := frame initial+16#64
  let slot := slotAddress initial i
  let first := m.writeN addr slot 8
  let second := first.writeSize .b slot (Value.trunc .b initial.regs.rdx)
  have covered : Span (table initial) slot 2 := by
    have base : (slotPiece initial i 0 2).base = slot := by
      rw [slot_base_eq,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    have space := slot_subset entry fit (off:=0) (n:=2) (by decide) (by decide)
    have valid := slot_valid entry fit (off:=0) (n:=2) (by decide) (by decide)
    intro b hb
    apply space
    rw [← base]
    exact Discv5.Bucket.X86_64.offset_in valid hb
  have apart (i j : Nat) (hi : i < 8) (hj : j < 2) :
      addr+BitVec.ofNat 64 i ≠ slot+BitVec.ofNat 64 j := by
    intro same
    exact entry.stackApart (table initial) (by simp) _ (workspace_span entry (off:=16) (by decide) i hi)
      (same.symm ▸ covered j hj)
  have key : second.readN addr 8 = first.readN addr 8 := by
    apply word_read_unchanged
    intro b hb j hj
    change j < 1 at hj
    have z : j = 0 := by omega
    subst j
    exact apart b 0 hb (by decide)
  have value : ((second.writeSize .b (slot+1#64) (Value.trunc .b initial.regs.r8))).readN addr 8 =
      second.readN addr 8 := by
    apply word_read_unchanged
    intro b hb j hj
    change j < 1 at hj
    have z : j = 0 := by omega
    subst j
    simpa using apart b 1 hb (by decide)
  exact value.trans (key.trans (read_write_word m addr slot))


theorem install_run {g : Grants} {initial s : Cpu} (entry : Entry g initial) (checked : CheckedCopy)
    (datum : DataFrame initial s.mem) (cursor : Cursor initial.rip 56 s)
    (args : LiveArguments initial s) {i : Nat} (fit : i < capacity)
    (index : s.regs.r15 = BitVec.ofNat 64 i) (direction : s.flags.df = false) :
    ∃ t, Replay initial.rip (continuation initial) s (installEvents initial i) t ∧
      t.rip = sitePC initial.rip 73 ∧ t.ms = none ∧ t.regs.rsp = frame initial ∧ t.regs.rax = 0#64 ∧
      t.mem = sampleWrite initial (sampleWrite initial (lengthWritten initial i s.mem) i true) i false ∧
      DataFrame initial t.mem := by
  let u := installPrefix initial s i
  obtain ⟨begun,uframe⟩ := install_prefix entry datum cursor args fit index
  have next : Cursor initial.rip 61 u := ⟨uframe.caller entry,cursor.live,rfl⟩
  have uargs : LiveArguments initial u := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals first | exact args.sp | exact args.state | exact args.key | exact args.keyLen | exact args.value | exact args.valLen
  have udir : u.flags.df = false := direction
  obtain ⟨v,kt,keys,vpc,vlive,vmem,vframe,vargs,vflags,ktrace⟩ :=
    payload_copy entry checked uframe true next uargs udir fit rfl
  have vc : Cursor initial.rip 65 v := ⟨vframe.caller entry,vlive,vpc⟩
  have recall := recover_slot entry vc
  have extent : Span (table initial)
      (slotAddress initial i + BitVec.ofNat 64 keyOffset)
      (readBytes u.mem (keyLoan initial).base (keyLoan initial).size).length := by
    rw [readBytes_length]
    have size := entry.keys.2
    change keyLength initial ≤ 16 at size
    have bound : keyOffset+(keyLoan initial).size ≤ slotSize := by
      change 8+keyLength initial ≤ 96
      omega
    have valid := slot_valid entry fit bound (by decide : keyOffset < slotSize)
    have cover := slot_subset entry fit bound (by decide : keyOffset < slotSize)
    intro off h
    apply cover
    rw [← slot_base_eq initial i keyOffset (keyLoan initial).size]
    exact Discv5.Bucket.X86_64.offset_in valid h
  have address : v.mem.readSize .q (v.regs.rsp+16#64) = slotAddress initial i := by
    rw [vargs.sp,vmem]
    exact (workspace_after_copy entry (sitePC initial.rip 65) extent (off:=16) (by decide)).trans
      (workspace_installed entry s.mem fit)
  let w := movePC v .rax (v.mem.readSize .q (v.regs.rsp+16#64)) (sitePC initial.rip 66)
  have wc : Cursor initial.rip 66 w := ⟨vframe.caller entry,vlive,rfl⟩
  have wargs : LiveArguments initial w :=
    ⟨vargs.sp,vargs.state,vargs.key,vargs.keyLen,vargs.value,vargs.valLen⟩
  have wdir : w.flags.df = false := by
    change v.flags.df = false
    rw [vflags]
    exact udir
  obtain ⟨x,vt,values,xpc,xlive,xmem,xframe,xargs,_,vtrace⟩ :=
    payload_copy (s:=w) entry checked vframe false wc wargs wdir fit address
  have xc : Cursor initial.rip 70 x := ⟨xframe.caller entry,xlive,xpc⟩
  let t := successStatus initial.rip x
  have path := begun.append (keys.append (recall.append (values.append (success_status entry xc))))
  rw [ktrace,vtrace,vargs.sp] at path
  have memory : t.mem = sampleWrite initial (sampleWrite initial (lengthWritten initial i s.mem) i true) i false := by
    change x.mem = _
    rw [xmem]
    change sampleWrite initial v.mem i false = _
    rw [vmem]
    rfl
  refine ⟨t,?_,rfl,xlive,xargs.sp,rfl,memory,xframe⟩
  simpa only [installEvents,leafPayloadEvents,List.append_assoc] using path

end Discv5.EntrySet.X86_64
