import Proofs.Discv5EntrySetX86_64Mutate
import Proofs.Discv5EntrySetX86_64Transfer

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside)

set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

structure LiveArguments (initial s : Cpu) : Prop where
  sp : s.regs.rsp = frame initial
  state : s.regs.rbx = stateAddress initial
  key : s.regs.rbp = (keyLoan initial).base
  keyLen : s.regs.r12 = initial.regs.rdx
  value : s.regs.r13 = (valueLoan initial).base
  valLen : s.regs.r14 = initial.regs.r8

theorem workspace_span {g : Grants} {s : Cpu} (entry : Entry g s) {off width : Nat}
    (fit : off+width ≤ 24) : Span (stack s) (frame s + BitVec.ofNat 64 off) width := by
  have base : frame s = (stack s).base+8#64 := by
    change s.regs.rsp-72#64 = s.regs.rsp-80#64+8#64
    rw [show 80#64 = 72#64+8#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [base]
  intro j hj
  rw [BitVec.add_assoc,BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add,← BitVec.ofNat_add]
  exact offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change 8+(off+j)<80; omega)

def lengthWritten (s : Cpu) (index : Nat) (m : Mem) : Mem :=
  let p := slotAddress s index
  ((m.writeN (frame s+16#64) p 8).writeSize .b p (Value.trunc .b s.regs.rdx)).writeSize .b (p+1#64) (Value.trunc .b s.regs.r8)

def installPrefix (initial s : Cpu) (index : Nat) : Cpu :=
  let a := multipliedTo initial.rip 57 s (BitVec.ofNat 64 (index*slotSize))
  let b := movePC a .rax (slotAddress initial index) (sitePC initial.rip 58)
  {b with rip := sitePC initial.rip 61, mem := lengthWritten initial index s.mem}

def installPrefixEvents (initial : Cpu) (index : Nat) : List Event :=
  let p := slotAddress initial index
  [marked initial.rip 56,marked initial.rip 57,
   .caller ⟨sitePC initial.rip 58,5,none,some (frame initial+16#64,8)⟩,
   .caller ⟨sitePC initial.rip 59,3,none,some (p,1)⟩,
   .caller ⟨sitePC initial.rip 60,4,none,some (p+1#64,1)⟩]

theorem install_prefix {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (datum : DataFrame initial s.mem) (cursor : Cursor initial.rip 56 s)
    (args : LiveArguments initial s) {i : Nat} (iFit : i < capacity)
    (index : s.regs.r15 = BitVec.ofNat 64 i) :
    Replay initial.rip (continuation initial) s (installPrefixEvents initial i) (installPrefix initial s i) ∧
      DataFrame initial (installPrefix initial s i).mem := by
  let p := slotAddress initial i
  let a := multipliedTo initial.rip 57 s (BitVec.ofNat 64 (i*slotSize))
  let b := movePC a .rax p (sitePC initial.rip 58)
  let mem₁ := s.mem.writeN (frame initial+16#64) p 8
  let mem₂ := mem₁.writeSize .b p (Value.trunc .b initial.regs.rdx)
  let c := {b with rip := sitePC initial.rip 59, mem := mem₁}
  let d := {c with rip := sitePC initial.rip 60, mem := mem₂}
  have first := mult_index_at (next:=57) entry cursor iFit index rfl (by decide)
  have ca : Cursor initial.rip 57 a := ⟨cursor.loaded,cursor.live,rfl⟩
  let make : Ea := {base := some .rbx,index := some .rax,disp := 504}
  have slot : make.offset a (a.rip+8#64) = p := by
    simp [make,Ea.offset,Scale.toVal,a,multipliedTo,Regs.get,Regs.set,p,slotAddress,entriesAddress,entriesOffset,args.state]
    rw [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (i*slotSize)),← BitVec.add_assoc]
  have second := lea_at (j:=58) entry ca .rax make 8 p rfl rfl slot (by decide)
  have cb : Cursor initial.rip 58 b := ⟨cursor.loaded,cursor.live,rfl⟩
  let pointer : Ea := {base := some .rsp,disp := 16}
  have eff : pointer.addr b (b.rip+5#64) = frame initial+16#64 := by
    simp [pointer,Ea.addr,Ea.offset,Regs.get,b,a,movePC,multipliedTo,Regs.set,args.sp]
  have third := word_write_at (j:=59) entry cb .rax pointer (frame initial+16#64) 5 rfl rfl eff (by decide)
  have frame₁ : DataFrame initial c.mem :=
    datum.store _ _ 8 (.inl (workspace_span entry (off:=16) (by decide)))
  have cc : Cursor initial.rip 59 c := ⟨frame₁.caller entry,cursor.live,rfl⟩
  let keyAddr : Ea := {base := some .rax}
  have keyPlace : keyAddr.addr c (c.rip+3#64) = p := by
    simp [keyAddr,Ea.addr,Ea.offset,Regs.get,c,b,a,movePC,multipliedTo,Regs.set]
  have fourth := byte_write_at (j:=60) entry cc .r12 keyAddr p 3 rfl rfl keyPlace (by decide)
  have keyLengthReg : c.getReg .b .r12 = Value.trunc .b initial.regs.rdx := by
    simp [c,b,a,movePC,multipliedTo,Regs.get,Regs.set,Cpu.getReg,args.keyLen]
  rw [keyLengthReg] at fourth
  have keyByte : Span (table initial) p 1 := by
    intro j hj
    have sub := slot_subset entry iFit (off:=0) (n:=1) (by decide) (by decide)
    apply sub
    have h := offset_in (slot_valid entry iFit (off:=0) (n:=1) (by decide) (by decide)) hj
    simpa only [slot_base_eq,BitVec.add_zero] using h
  have frame₂ : DataFrame initial d.mem := frame₁.store _ _ 1 (.inr keyByte)
  have cd : Cursor initial.rip 60 d := ⟨frame₂.caller entry,cursor.live,rfl⟩
  let valAddr : Ea := {base := some .rax,disp := 1}
  have valPlace : valAddr.addr d (d.rip+4#64) = p+1#64 := by
    simp [valAddr,Ea.addr,Ea.offset,Regs.get,d,c,b,a,movePC,multipliedTo,Regs.set]
  have fifth := byte_write_at (j:=61) entry cd .r14 valAddr (p+1#64) 4 rfl rfl valPlace (by decide)
  have valLenReg : d.getReg .b .r14 = Value.trunc .b initial.regs.r8 := by
    simp [d,c,b,a,movePC,multipliedTo,Regs.get,Regs.set,Cpu.getReg,args.valLen]
  rw [valLenReg] at fifth
  have valueByte : Span (table initial) (p+1#64) 1 := by
    intro j hj
    have sub := slot_subset entry iFit (off:=1) (n:=1) (by decide) (by decide)
    apply sub
    have h := offset_in (slot_valid entry iFit (off:=1) (n:=1) (by decide) (by decide)) hj
    simpa only [slot_base_eq] using h
  exact ⟨first.append (second.append (third.append (fourth.append fifth))), frame₂.store _ _ 1 (.inr valueByte)⟩

end Discv5.EntrySet.X86_64
