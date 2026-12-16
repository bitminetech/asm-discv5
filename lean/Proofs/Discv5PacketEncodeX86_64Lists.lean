import Proofs.Discv5PacketEncodeX86_64Word

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 7400000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Discv5.Baseline

def aadList1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rax := s.mem.readSize .q (s.regs.rsp + 2344#64)}, rip := u.rip + 8#64}
def aadList2 (base : Val) (s : Cpu) : Cpu :=
  putWord (aadList1 s) (sitePC base 96) (s.regs.rbx + 544#64) (s.mem.readSize .q (s.regs.rsp + 2344#64))
def aadList3 (base : Val) (s : Cpu) : Cpu :=
  putWord (aadList2 base s) (sitePC base 97) (s.regs.rbx + 528#64) (536#64)
def aadListState (base : Val) (s : Cpu) : Cpu :=
  putWord (aadList3 base s) (sitePC base 98) (s.regs.rbx + 536#64) (24#64)

def aadListTrace (base : Val) (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.mov .q (.reg .rax) (.mem (wordEA .rsp 2344)),8⟩),
   (aadList1 s,⟨.mov .q (.mem (wordEA .rbx 544)) (.reg .rax),7⟩),
   (aadList2 base s,⟨.mov .q (.mem (wordEA .rbx 528)) (.imm 536),11⟩),
   (aadList3 base s,⟨.mov .q (.mem (wordEA .rbx 536)) (.imm 24),11⟩)]

theorem aadList_path (rel : Relocations base p calls) (start : Cursor base calls 94 s)
    (fit : Region.Valid ⟨base,extent⟩)
    (sep1 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rbx + 544#64) + BitVec.ofNat 64 k))
    (sep2 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rbx + 528#64) + BitVec.ofNat 64 k))
    (sep3 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rbx + 536#64) + BitVec.ofNat 64 k)) :
    let t := aadListState base s
    Path base s (aadListTrace base s) t ∧ Cursor base calls 98 t ∧
    t.regs.rax = s.mem.readSize .q (s.regs.rsp + 2344#64) ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = (((s.mem.writeSize .q (s.regs.rbx + 544#64) (s.mem.readSize .q (s.regs.rsp + 2344#64))).writeSize .q (s.regs.rbx + 528#64) (536#64)).writeSize .q (s.regs.rbx + 536#64) (24#64)) := by
  let u1 := aadList1 s
  have c1 : Cursor base calls 95 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 8#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have a0 : step ⟨.mov .q (.reg .rax) (.mem (wordEA .rsp 2344)),8⟩ s = u1 := by
    rw [step_mov_reg_mem .q .rax _ start.live rfl]
    simp [u1,aadList1,Value.writeView_q,Regs.set,wordEA,Ea.offset,Regs.get,Ea.addr]
  have e0 : Path base s [(s,⟨.mov .q (.reg .rax) (.mem (wordEA .rsp 2344)),8⟩)] u1 :=
    start.more rel rfl a0 (.done _)
  let u2 := aadList2 base s
  have both1 : Path base u1 [(u1,⟨.mov .q (.mem (wordEA .rbx 544)) (.reg .rax),7⟩)] u2 ∧
      Cursor base calls 96 u2 :=
    store_dword (j := 96) rel c1 fit
      ⟨.mov .q (.mem (wordEA .rbx 544)) (.reg .rax),7⟩ .rbx 544 (s.regs.rbx + 544#64)
    (s.mem.readSize .q (s.regs.rsp + 2344#64)) 7 rfl (.inr ⟨.rax,rfl,rfl⟩) rfl rfl sep1
  have e1 := both1.1
  have c2 := both1.2
  let u3 := aadList3 base s
  have both2 : Path base u2 [(u2,⟨.mov .q (.mem (wordEA .rbx 528)) (.imm 536),11⟩)] u3 ∧
      Cursor base calls 97 u3 :=
    store_dword (j := 97) rel c2 fit
      ⟨.mov .q (.mem (wordEA .rbx 528)) (.imm 536),11⟩ .rbx 528 (s.regs.rbx + 528#64)
    (536#64) 11 rfl (.inl rfl) rfl rfl sep2
  have e2 := both2.1
  have c3 := both2.2
  let u4 := aadListState base s
  have both3 : Path base u3 [(u3,⟨.mov .q (.mem (wordEA .rbx 536)) (.imm 24),11⟩)] u4 ∧
      Cursor base calls 98 u4 :=
    store_dword (j := 98) rel c3 fit
      ⟨.mov .q (.mem (wordEA .rbx 536)) (.imm 24),11⟩ .rbx 536 (s.regs.rbx + 536#64)
    (24#64) 11 rfl (.inl rfl) rfl rfl sep3
  have e3 := both3.1
  have c4 := both3.2
  exact ⟨e0.append (e1.append (e2.append (e3))),c4,rfl,rfl,rfl⟩

def plainList1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rcx := s.regs.rax}, rip := u.rip + 3#64}
def plainList2 (s : Cpu) : Cpu :=
  let u := plainList1 s
  {u with regs := {u.regs with rcx := s.regs.rax - 16#64}, rip := u.rip + 4#64, flags := Flags.sub .q (s.regs.rax) 16#64 u.flags}
def plainList3 (base : Val) (s : Cpu) : Cpu :=
  putWord (plainList2 s) (sitePC base 101) (s.regs.rsp + 16#64) (s.regs.rax - 16#64)
def plainList4 (base : Val) (s : Cpu) : Cpu :=
  putWord (plainList3 base s) (sitePC base 102) (s.regs.rsp + 0#64) (520#64)
def plainListState (base : Val) (s : Cpu) : Cpu :=
  putWord (plainList4 base s) (sitePC base 103) (s.regs.rsp + 8#64) (24#64)

def plainListTrace (base : Val) (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.mov .q (.reg .rcx) (.reg .rax),3⟩),
   (plainList1 s,⟨.bin .sub .q (.reg .rcx) (.imm 16),4⟩),
   (plainList2 s,⟨.mov .q (.mem (wordEA .rsp 16)) (.reg .rcx),5⟩),
   (plainList3 base s,⟨.mov .q (.mem (wordEA .rsp 0)) (.imm 520),8⟩),
   (plainList4 base s,⟨.mov .q (.mem (wordEA .rsp 8)) (.imm 24),9⟩)]

theorem plainList_path (rel : Relocations base p calls) (start : Cursor base calls 98 s)
    (fit : Region.Valid ⟨base,extent⟩)
    (sep2 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 16#64) + BitVec.ofNat 64 k))
    (sep3 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 0#64) + BitVec.ofNat 64 k))
    (sep4 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 8#64) + BitVec.ofNat 64 k)) :
    let t := plainListState base s
    Path base s (plainListTrace base s) t ∧ Cursor base calls 103 t ∧
    t.regs.rcx = s.regs.rax - 16#64 ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = (((s.mem.writeSize .q (s.regs.rsp + 16#64) (s.regs.rax - 16#64)).writeSize .q (s.regs.rsp + 0#64) (520#64)).writeSize .q (s.regs.rsp + 8#64) (24#64)) := by
  let u1 := plainList1 s
  have c1 : Cursor base calls 99 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 3#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have a0 : step ⟨.mov .q (.reg .rcx) (.reg .rax),3⟩ s = u1 := by
    rw [step_mov_reg_reg .q .rcx .rax start.live]
    simp [u1,plainList1,Value.writeView_q,Regs.set,Cpu.getReg,Regs.get]
  have e0 : Path base s [(s,⟨.mov .q (.reg .rcx) (.reg .rax),3⟩)] u1 :=
    start.more rel rfl a0 (.done _)
  let u2 := plainList2 s
  have c2 : Cursor base calls 100 u2 := by
    refine ⟨c1.live,?_,c1.image⟩
    change u1.rip + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]; rfl
  have a1 : step ⟨.bin .sub .q (.reg .rcx) (.imm 16),4⟩ u1 = u2 := by
    rw [Discv5.Bucket.X86_64.immediate_sub _ _ _ _ c1.live]
    simp [u2,plainList2,u1,plainList1,Value.writeView_q,Regs.set,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get]
  have e1 : Path base u1 [(u1,⟨.bin .sub .q (.reg .rcx) (.imm 16),4⟩)] u2 :=
    c1.more rel rfl a1 (.done _)
  let u3 := plainList3 base s
  have both2 : Path base u2 [(u2,⟨.mov .q (.mem (wordEA .rsp 16)) (.reg .rcx),5⟩)] u3 ∧
      Cursor base calls 101 u3 :=
    store_dword (j := 101) rel c2 fit
      ⟨.mov .q (.mem (wordEA .rsp 16)) (.reg .rcx),5⟩ .rsp 16 (s.regs.rsp + 16#64)
    (s.regs.rax - 16#64) 5 rfl (.inr ⟨.rcx,rfl,rfl⟩) rfl rfl sep2
  have e2 := both2.1
  have c3 := both2.2
  let u4 := plainList4 base s
  have both3 : Path base u3 [(u3,⟨.mov .q (.mem (wordEA .rsp 0)) (.imm 520),8⟩)] u4 ∧
      Cursor base calls 102 u4 :=
    store_dword (j := 102) rel c3 fit
      ⟨.mov .q (.mem (wordEA .rsp 0)) (.imm 520),8⟩ .rsp 0 (s.regs.rsp + 0#64)
    (520#64) 8 rfl (.inl rfl) rfl rfl sep3
  have e3 := both3.1
  have c4 := both3.2
  let u5 := plainListState base s
  have both4 : Path base u4 [(u4,⟨.mov .q (.mem (wordEA .rsp 8)) (.imm 24),9⟩)] u5 ∧
      Cursor base calls 103 u5 :=
    store_dword (j := 103) rel c4 fit
      ⟨.mov .q (.mem (wordEA .rsp 8)) (.imm 24),9⟩ .rsp 8 (s.regs.rsp + 8#64)
    (24#64) 9 rfl (.inl rfl) rfl rfl sep4
  have e4 := both4.1
  have c5 := both4.2
  exact ⟨e0.append (e1.append (e2.append (e3.append (e4)))),c5,rfl,rfl,rfl⟩

def maskList1 (base : Val) (s : Cpu) : Cpu :=
  putWord (s) (sitePC base 104) (s.regs.rsp + 536#64) (0#64)
def maskList2 (base : Val) (s : Cpu) : Cpu :=
  putWord (maskList1 base s) (sitePC base 105) (s.regs.rsp + 520#64) (520#64)
def maskListState (base : Val) (s : Cpu) : Cpu :=
  putWord (maskList2 base s) (sitePC base 106) (s.regs.rsp + 528#64) (24#64)

def maskListTrace (base : Val) (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.mov .q (.mem (wordEA .rsp 536)) (.imm 0),12⟩),
   (maskList1 base s,⟨.mov .q (.mem (wordEA .rsp 520)) (.imm 520),12⟩),
   (maskList2 base s,⟨.mov .q (.mem (wordEA .rsp 528)) (.imm 24),12⟩)]

theorem maskList_path (rel : Relocations base p calls) (start : Cursor base calls 103 s)
    (fit : Region.Valid ⟨base,extent⟩)
    (sep0 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 536#64) + BitVec.ofNat 64 k))
    (sep1 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 520#64) + BitVec.ofNat 64 k))
    (sep2 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 528#64) + BitVec.ofNat 64 k)) :
    let t := maskListState base s
    Path base s (maskListTrace base s) t ∧ Cursor base calls 106 t ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = (((s.mem.writeSize .q (s.regs.rsp + 536#64) (0#64)).writeSize .q (s.regs.rsp + 520#64) (520#64)).writeSize .q (s.regs.rsp + 528#64) (24#64)) := by
  let u1 := maskList1 base s
  have both0 : Path base s [(s,⟨.mov .q (.mem (wordEA .rsp 536)) (.imm 0),12⟩)] u1 ∧
      Cursor base calls 104 u1 :=
    store_dword (j := 104) rel start fit
      ⟨.mov .q (.mem (wordEA .rsp 536)) (.imm 0),12⟩ .rsp 536 (s.regs.rsp + 536#64)
    (0#64) 12 rfl (.inl rfl) rfl rfl sep0
  have e0 := both0.1
  have c1 := both0.2
  let u2 := maskList2 base s
  have both1 : Path base u1 [(u1,⟨.mov .q (.mem (wordEA .rsp 520)) (.imm 520),12⟩)] u2 ∧
      Cursor base calls 105 u2 :=
    store_dword (j := 105) rel c1 fit
      ⟨.mov .q (.mem (wordEA .rsp 520)) (.imm 520),12⟩ .rsp 520 (s.regs.rsp + 520#64)
    (520#64) 12 rfl (.inl rfl) rfl rfl sep1
  have e1 := both1.1
  have c2 := both1.2
  let u3 := maskListState base s
  have both2 : Path base u2 [(u2,⟨.mov .q (.mem (wordEA .rsp 528)) (.imm 24),12⟩)] u3 ∧
      Cursor base calls 106 u3 :=
    store_dword (j := 106) rel c2 fit
      ⟨.mov .q (.mem (wordEA .rsp 528)) (.imm 24),12⟩ .rsp 528 (s.regs.rsp + 528#64)
    (24#64) 12 rfl (.inl rfl) rfl rfl sep2
  have e2 := both2.1
  have c3 := both2.2
  exact ⟨e0.append (e1.append (e2)),c3,rfl,rfl⟩

def wireList1 (base : Val) (s : Cpu) : Cpu :=
  putWord (s) (sitePC base 116) (s.regs.r14 + 8#64) (24#64)
def wireList2 (base : Val) (s : Cpu) : Cpu :=
  let u := wireList1 base s
  {u with regs := {u.regs with rax := (s.mem.writeSize .q (s.regs.r14 + 8#64) (24#64)).readSize .q (s.regs.rsp + 2352#64)}, rip := u.rip + 8#64}
def wireListState (base : Val) (s : Cpu) : Cpu :=
  putWord (wireList2 base s) (sitePC base 118) (s.regs.r14 + 16#64) ((s.mem.writeSize .q (s.regs.r14 + 8#64) (24#64)).readSize .q (s.regs.rsp + 2352#64))

def wireListTrace (base : Val) (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.mov .q (.mem (wordEA .r14 8)) (.imm 24),8⟩),
   (wireList1 base s,⟨.mov .q (.reg .rax) (.mem (wordEA .rsp 2352)),8⟩),
   (wireList2 base s,⟨.mov .q (.mem (wordEA .r14 16)) (.reg .rax),4⟩)]

theorem wireList_path (rel : Relocations base p calls) (start : Cursor base calls 115 s)
    (fit : Region.Valid ⟨base,extent⟩)
    (sep0 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.r14 + 8#64) + BitVec.ofNat 64 k))
    (sep2 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.r14 + 16#64) + BitVec.ofNat 64 k)) :
    let t := wireListState base s
    Path base s (wireListTrace base s) t ∧ Cursor base calls 118 t ∧
    t.regs.rax = (s.mem.writeSize .q (s.regs.r14 + 8#64) (24#64)).readSize .q (s.regs.rsp + 2352#64) ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = ((s.mem.writeSize .q (s.regs.r14 + 8#64) (24#64)).writeSize .q (s.regs.r14 + 16#64) ((s.mem.writeSize .q (s.regs.r14 + 8#64) (24#64)).readSize .q (s.regs.rsp + 2352#64))) := by
  let u1 := wireList1 base s
  have both0 : Path base s [(s,⟨.mov .q (.mem (wordEA .r14 8)) (.imm 24),8⟩)] u1 ∧
      Cursor base calls 116 u1 :=
    store_dword (j := 116) rel start fit
      ⟨.mov .q (.mem (wordEA .r14 8)) (.imm 24),8⟩ .r14 8 (s.regs.r14 + 8#64)
    (24#64) 8 rfl (.inl rfl) rfl rfl sep0
  have e0 := both0.1
  have c1 := both0.2
  let u2 := wireList2 base s
  have c2 : Cursor base calls 117 u2 := by
    refine ⟨c1.live,?_,c1.image⟩
    change u1.rip + 8#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]; rfl
  have a1 : step ⟨.mov .q (.reg .rax) (.mem (wordEA .rsp 2352)),8⟩ u1 = u2 := by
    rw [step_mov_reg_mem .q .rax _ c1.live rfl]
    simp [u2,wireList2,u1,wireList1,Value.writeView_q,Regs.set,wordEA,Ea.offset,Regs.get,Ea.addr,putWord]
  have e1 : Path base u1 [(u1,⟨.mov .q (.reg .rax) (.mem (wordEA .rsp 2352)),8⟩)] u2 :=
    c1.more rel rfl a1 (.done _)
  let u3 := wireListState base s
  have both2 : Path base u2 [(u2,⟨.mov .q (.mem (wordEA .r14 16)) (.reg .rax),4⟩)] u3 ∧
      Cursor base calls 118 u3 :=
    store_dword (j := 118) rel c2 fit
      ⟨.mov .q (.mem (wordEA .r14 16)) (.reg .rax),4⟩ .r14 16 (s.regs.r14 + 16#64)
    ((s.mem.writeSize .q (s.regs.r14 + 8#64) (24#64)).readSize .q (s.regs.rsp + 2352#64)) 4 rfl (.inr ⟨.rax,rfl,rfl⟩) rfl rfl sep2
  have e2 := both2.1
  have c3 := both2.2
  exact ⟨e0.append (e1.append (e2)),c3,rfl,rfl,rfl⟩

def tailSlotState (base : Val) (s : Cpu) : Cpu :=
  putWord (s) (sitePC base 128) (s.regs.rsp + 2360#64) (s.regs.rax)

def tailSlotTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.mov .q (.mem (wordEA .rsp 2360)) (.reg .rax),8⟩)]

theorem tailSlot_path (rel : Relocations base p calls) (start : Cursor base calls 127 s)
    (fit : Region.Valid ⟨base,extent⟩)
    (sep0 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 2360#64) + BitVec.ofNat 64 k)) :
    let t := tailSlotState base s
    Path base s (tailSlotTrace s) t ∧ Cursor base calls 128 t ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = (s.mem.writeSize .q (s.regs.rsp + 2360#64) (s.regs.rax)) := by
  let u1 := tailSlotState base s
  have both0 : Path base s [(s,⟨.mov .q (.mem (wordEA .rsp 2360)) (.reg .rax),8⟩)] u1 ∧
      Cursor base calls 128 u1 :=
    store_dword (j := 128) rel start fit
      ⟨.mov .q (.mem (wordEA .rsp 2360)) (.reg .rax),8⟩ .rsp 2360 (s.regs.rsp + 2360#64)
    (s.regs.rax) 8 rfl (.inr ⟨.rax,rfl,rfl⟩) rfl rfl sep0
  have e0 := both0.1
  have c1 := both0.2
  exact ⟨e0,c1,rfl,rfl⟩

def cipherList1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rax := s.regs.rsp + 1040#64}, rip := u.rip + 8#64}
def cipherList2 (base : Val) (s : Cpu) : Cpu :=
  putWord (cipherList1 s) (sitePC base 132) (s.regs.rsp + 1040#64 + 16#64) (0#64)
def cipherList3 (base : Val) (s : Cpu) : Cpu :=
  putWord (cipherList2 base s) (sitePC base 133) (s.regs.rsp + 1040#64 + 0#64) (1304#64)
def cipherListState (base : Val) (s : Cpu) : Cpu :=
  putWord (cipherList3 base s) (sitePC base 134) (s.regs.rsp + 1040#64 + 8#64) (24#64)

def cipherListTrace (base : Val) (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.lea .q .rax (wordEA .rsp 1040),8⟩),
   (cipherList1 s,⟨.mov .q (.mem (wordEA .rax 16)) (.imm 0),8⟩),
   (cipherList2 base s,⟨.mov .q (.mem (wordEA .rax 0)) (.imm 1304),7⟩),
   (cipherList3 base s,⟨.mov .q (.mem (wordEA .rax 8)) (.imm 24),8⟩)]

theorem cipherList_path (rel : Relocations base p calls) (start : Cursor base calls 130 s)
    (fit : Region.Valid ⟨base,extent⟩)
    (sep1 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 1040#64 + 16#64) + BitVec.ofNat 64 k))
    (sep2 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 1040#64 + 0#64) + BitVec.ofNat 64 k))
    (sep3 : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ ((s.regs.rsp + 1040#64 + 8#64) + BitVec.ofNat 64 k)) :
    let t := cipherListState base s
    Path base s (cipherListTrace base s) t ∧ Cursor base calls 134 t ∧
    t.regs.rax = s.regs.rsp + 1040#64 ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = (((s.mem.writeSize .q (s.regs.rsp + 1040#64 + 16#64) (0#64)).writeSize .q (s.regs.rsp + 1040#64 + 0#64) (1304#64)).writeSize .q (s.regs.rsp + 1040#64 + 8#64) (24#64)) := by
  let u1 := cipherList1 s
  have c1 : Cursor base calls 131 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 8#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have a0 : step ⟨.lea .q .rax (wordEA .rsp 1040),8⟩ s = u1 := by
    rw [step_lea .q .rax _ start.live rfl]
    simp [u1,cipherList1,Value.writeView_q,Regs.set,wordEA,Ea.offset,Regs.get]
  have e0 : Path base s [(s,⟨.lea .q .rax (wordEA .rsp 1040),8⟩)] u1 :=
    start.more rel rfl a0 (.done _)
  let u2 := cipherList2 base s
  have both1 : Path base u1 [(u1,⟨.mov .q (.mem (wordEA .rax 16)) (.imm 0),8⟩)] u2 ∧
      Cursor base calls 132 u2 :=
    store_dword (j := 132) rel c1 fit
      ⟨.mov .q (.mem (wordEA .rax 16)) (.imm 0),8⟩ .rax 16 (s.regs.rsp + 1040#64 + 16#64)
    (0#64) 8 rfl (.inl rfl) rfl rfl sep1
  have e1 := both1.1
  have c2 := both1.2
  let u3 := cipherList3 base s
  have both2 : Path base u2 [(u2,⟨.mov .q (.mem (wordEA .rax 0)) (.imm 1304),7⟩)] u3 ∧
      Cursor base calls 133 u3 :=
    store_dword (j := 133) rel c2 fit
      ⟨.mov .q (.mem (wordEA .rax 0)) (.imm 1304),7⟩ .rax 0 (s.regs.rsp + 1040#64 + 0#64)
    (1304#64) 7 rfl (.inl rfl) rfl rfl sep2
  have e2 := both2.1
  have c3 := both2.2
  let u4 := cipherListState base s
  have both3 : Path base u3 [(u3,⟨.mov .q (.mem (wordEA .rax 8)) (.imm 24),8⟩)] u4 ∧
      Cursor base calls 134 u4 :=
    store_dword (j := 134) rel c3 fit
      ⟨.mov .q (.mem (wordEA .rax 8)) (.imm 24),8⟩ .rax 8 (s.regs.rsp + 1040#64 + 8#64)
    (24#64) 8 rfl (.inl rfl) rfl rfl sep3
  have e3 := both3.1
  have c4 := both3.2
  exact ⟨e0.append (e1.append (e2.append (e3))),c4,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
