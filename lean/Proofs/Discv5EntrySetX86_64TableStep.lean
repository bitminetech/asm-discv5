import Proofs.Discv5EntrySetX86_64Prepare
import Proofs.Discv5EntrySetX86_64KeyBounds
import X86.Effects

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

def tableGate (base : Address) (s : Cpu) : Cpu :=
  let ct := s.mem.readSize .q s.regs.rsp
  let flags := Flags.sub .q s.regs.r15 ct s.flags
  {s with flags, rip := sitePC base (if ct ≤ s.regs.r15 then 37 else 17)}

theorem table_gate {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 15 s) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 15,4,some (s.regs.rsp,8),none⟩, marked initial.rip 16]
      (tableGate initial.rip s) := by
  let ct := s.mem.readSize .q s.regs.rsp
  let a := {s with flags := Flags.sub .q s.regs.r15 ct s.flags, rip := sitePC initial.rip 16}
  have first : Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 15,4,some (s.regs.rsp,8),none⟩] a := by
    apply retire_at entry cursor
    · change step ⟨.bin .cmp .q (.reg .r15) (.mem {base := some .rsp}),4⟩ s = _
      have ip : s.rip+4#64 = sitePC initial.rip 16 := by
        rw [cursor.pc, site_add initial.rip 15 16 4#64 (by decide)]
      have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
      simp [step,Cpu.stopped,cursor.live,Cpu.readOperand,Cpu.getReg,Value.trunc,Size.mask,mask,
        Ea.addr,Ea.offset,Regs.get,ct,a,Cpu.setFlags,Cpu.setRip,Cpu.readMem,wellFormed2,Operand.locked,Operand.isMem,ip]
    · change (⟨s.rip,4,some (s.regs.rsp+0#64+0#64,8),none⟩ : Access) = _
      simp only [cursor.pc,BitVec.add_zero]
  have middle : Cursor initial.rip 16 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have test : Cc.ae.eval a.flags = decide (ct ≤ s.regs.r15) := unsigned_at_least _ _ _
  by_cases endOfTable : ct ≤ s.regs.r15
  · have exit := branch_at (j:=37) entry middle .ae 63 2 true rfl (test.trans (decide_eq_true_eq.mpr endOfTable)) (by decide)
    change Replay initial.rip (continuation initial) s _ (a.setRip (sitePC initial.rip (if ct ≤ s.regs.r15 then 37 else 17)))
    rw [if_pos endOfTable]
    exact first.append exit
  · have body := branch_at (j:=17) entry middle .ae 63 2 false rfl (test.trans (decide_eq_false_iff_not.mpr endOfTable)) (by decide)
    change Replay initial.rip (continuation initial) s _ (a.setRip (sitePC initial.rip (if ct ≤ s.regs.r15 then 37 else 17)))
    rw [if_neg endOfTable]
    exact first.append body

def multipliedTo (base : Address) (next : Site) (s : Cpu) (value : Address) : Cpu :=
  let n := s.oracle.cursor
  let flags := Flags.mulFlags (Value.imulOverflow .q s.regs.r15 96#64)
    (s.oracle.bits n) (s.oracle.bits (n+1)) (s.oracle.bits (n+2)) (s.oracle.bits (n+3)) s.flags
  let oracle := {s.oracle with cursor := n+4}
  {s with rip := sitePC base next, regs := s.regs.set .rax value, flags, oracle}

def multiplied (base : Address) (s : Cpu) (value : Address) : Cpu := multipliedTo base 18 s value

theorem table_product (i : Nat) (fit : i < capacity) :
    (Value.imulPair .q (BitVec.ofNat 64 i) 96#64).1 = BitVec.ofNat 64 (i*slotSize) := by
  exact (show ∀ x : Fin 16, (Value.imulPair .q (BitVec.ofNat 64 x.val) 96#64).1 =
    BitVec.ofNat 64 (x.val*slotSize) from by decide +kernel) ⟨i,fit⟩

theorem mult_index_at {g : Grants} {initial s : Cpu} {start next : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip start s) {i : Nat} (bound : i < capacity)
    (index : s.regs.r15 = BitVec.ofNat 64 i)
    (op : instructionAt start = ⟨.imulr .q .rax (.reg .r15) (some 96),4⟩)
    (edge : BitVec.ofNat 64 offsets[start.val]!+4#64 = BitVec.ofNat 64 offsets[next.val]!) :
    Replay initial.rip (continuation initial) s [marked initial.rip start]
      (multipliedTo initial.rip next s (BitVec.ofNat 64 (i*slotSize))) := by
  apply retire_at entry cursor
  · rw [op, step_imulr .q .rax (.reg .r15) (some 96) cursor.live (by decide) rfl, cursor.pc,
      site_add _ _ _ _ edge]
    simp only [Cpu.readOperand,Cpu.getReg,Regs.get,Value.trunc,
      show Size.mask .q = BitVec.allOnes 64 from rfl,
      Bool.false_eq_true,if_false,BitVec.and_allOnes,Value.writeView_q,multipliedTo]
    rw [index,show (96 : Address) = 96#64 from rfl,table_product i bound]
  · rw [op]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cursor.pc

theorem mult_at {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 17 s) {i : Nat} (bound : i < capacity)
    (index : s.regs.r15 = BitVec.ofNat 64 i) :
    Replay initial.rip (continuation initial) s [marked initial.rip 17]
      (multiplied initial.rip s (BitVec.ofNat 64 (i*slotSize))) :=
  mult_index_at entry cursor bound index rfl (by decide)

theorem lea_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (dst : GPR) (ea : Ea) (len : Nat) (value : Address)
    (op : instructionAt i = ⟨.lea .q dst ea,len⟩) (unlocked : ea.lock = false)
    (effective : ea.offset s (s.rip+BitVec.ofNat 64 len) = value)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [marked initial.rip i]
      (movePC s dst value (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op, step_lea .q dst ea cursor.live unlocked, effective, cursor.pc, site_add _ i j _ edge]
    simp [movePC,Value.writeView_q]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

def openSlot (initial s : Cpu) (index : Nat) : Cpu :=
  let a := multiplied initial.rip s (BitVec.ofNat 64 (index*slotSize))
  let b := movePC a .r8 (slotAddress initial index) (sitePC initial.rip 19)
  let c := movePC b .r9 ((s.mem.read (slotAddress initial index)).zeroExtend 64) (sitePC initial.rip 20)
  let d := movePC c .r10 (slotAddress initial index+8#64) (sitePC initial.rip 21)
  zeroed initial.rip 22 d .rcx

theorem open_slot {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 17 s) {i : Nat} (fit : i < capacity)
    (position : s.regs.r15 = BitVec.ofNat 64 i) (state : s.regs.rbx = stateAddress initial) :
    Replay initial.rip (continuation initial) s
      [marked initial.rip 17,marked initial.rip 18,
       .caller ⟨sitePC initial.rip 19,4,some (slotAddress initial i,1),none⟩,
       marked initial.rip 20,marked initial.rip 21]
      (openSlot initial s i) := by
  let a := multiplied initial.rip s (BitVec.ofNat 64 (i*slotSize))
  let b := movePC a .r8 (slotAddress initial i) (sitePC initial.rip 19)
  let c := movePC b .r9 ((s.mem.read (slotAddress initial i)).zeroExtend 64) (sitePC initial.rip 20)
  let d := movePC c .r10 (slotAddress initial i+8#64) (sitePC initial.rip 21)
  have first := mult_at entry cursor fit position
  let addr : Ea := {base := some .rbx,index := some .rax,disp := 504}
  let byte : Ea := {base := some .r8}
  let buf : Ea := {base := some .r8,disp := 8}
  have ca : Cursor initial.rip 18 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have cb : Cursor initial.rip 19 b := ⟨cursor.loaded,cursor.live,rfl⟩
  have cc : Cursor initial.rip 20 c := ⟨cursor.loaded,cursor.live,rfl⟩
  have cd : Cursor initial.rip 21 d := ⟨cursor.loaded,cursor.live,rfl⟩
  have addressed : addr.offset a (a.rip+8#64) = slotAddress initial i := by
    simp [addr,Ea.offset,Scale.toVal,a,multiplied,multipliedTo,Regs.get,Regs.set,slotAddress,entriesAddress,entriesOffset,state]
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (i*slotSize)), ← BitVec.add_assoc]
  have two := lea_at (j:=19) entry ca .r8 addr 8 (slotAddress initial i) rfl rfl addressed (by decide)
  have byteAt : byte.addr b (b.rip+4#64) = slotAddress initial i := by
    simp [byte,Ea.addr,Ea.offset,b,movePC,Regs.get,Regs.set]
  have three := byte_read_at (j:=20) entry cb .r9 byte (slotAddress initial i) 4 rfl rfl byteAt (by decide)
  have bufAt : buf.offset c (c.rip+4#64) = slotAddress initial i+8#64 := by
    simp [buf,Ea.offset,c,b,movePC,Regs.get,Regs.set]
  have four := lea_at (j:=21) entry cc .r10 buf 4 (slotAddress initial i+8#64) rfl rfl bufAt (by decide)
  have five := zero_at (j:=22) entry cd .rcx 2 rfl (by decide)
  exact first.append (two.append (three.append (four.append five)))

theorem next_slot {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 35 s) :
    Replay initial.rip (continuation initial) s ([35,36].map (marked initial.rip))
      ((incremented s .r15 (sitePC initial.rip 36)).setRip (sitePC initial.rip 15)) := by
  have bump := inc_at (j:=36) entry cursor .r15 3 rfl (by decide)
  let t := incremented s .r15 (sitePC initial.rip 36)
  have mid : Cursor initial.rip 36 t := ⟨cursor.loaded,cursor.live,rfl⟩
  exact bump.append (jump_at (j:=15) entry mid (-69#64) rfl (by decide))

end Discv5.EntrySet.X86_64
