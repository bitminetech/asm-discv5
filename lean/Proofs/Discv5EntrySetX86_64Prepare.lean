import Proofs.Discv5EntrySetX86_64Stack

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside)
open Discv5.ENRTextDecode.X86_64 (word_read_unchanged)

set_option maxRecDepth 5500

def reserve (base : Address) (s : Cpu) : Cpu :=
  {s with rip := sitePC base 7, regs := s.regs.set .rsp (s.regs.rsp-24#64), flags := Flags.sub .q s.regs.rsp 24 s.flags}

theorem reserve_at {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 6 s) :
    Replay initial.rip (continuation initial) s [marked initial.rip 6] (reserve initial.rip s) := by
  refine retire_at entry cursor ?_ ?_
  · change step ⟨.bin .sub .q (.reg .rsp) (.imm 24),4⟩ s = _
    rw [step_sub_reg_imm .q .rsp 24 cursor.live, cursor.pc, site_add initial.rip 6 7 4#64 (by decide)]
    have mask (a : Address) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
    simp [reserve,Cpu.getReg,Regs.get,Value.writeView_q,Flags.subResult,Value.trunc,Size.mask,mask]
  · change (⟨s.rip,4,none,none⟩ : Access) = _
    rw [cursor.pc]
    rfl

def arranged (base : Address) (s : Cpu) :=
  let a := movePC s .rbx s.regs.rdi (sitePC base 8)
  let b := movePC a .rbp s.regs.rsi (sitePC base 9)
  let c := movePC b .r12 s.regs.rdx (sitePC base 10)
  let d := movePC c .r13 s.regs.rcx (sitePC base 11)
  movePC d .r14 s.regs.r8 (sitePC base 12)

theorem arrange {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 7 s) :
    Replay initial.rip (continuation initial) s ([7,8,9,10,11].map (marked initial.rip))
      (arranged initial.rip s) := by
  let a := movePC s .rbx s.regs.rdi (sitePC initial.rip 8)
  let b := movePC a .rbp s.regs.rsi (sitePC initial.rip 9)
  let c := movePC b .r12 s.regs.rdx (sitePC initial.rip 10)
  let d := movePC c .r13 s.regs.rcx (sitePC initial.rip 11)
  have ca : Cursor initial.rip 8 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have cb : Cursor initial.rip 9 b := ⟨cursor.loaded,cursor.live,rfl⟩
  have cc : Cursor initial.rip 10 c := ⟨cursor.loaded,cursor.live,rfl⟩
  have cd : Cursor initial.rip 11 d := ⟨cursor.loaded,cursor.live,rfl⟩
  exact (move_at (j:=8) entry cursor .rbx .rdi 3 rfl (by decide)).append
    ((move_at (j:=9) entry ca .rbp .rsi 3 rfl (by decide)).append
      ((move_at (j:=10) entry cb .r12 .rdx 3 rfl (by decide)).append
        ((move_at (j:=11) entry cc .r13 .rcx 3 rfl (by decide)).append
          (move_at (j:=12) entry cd .r14 .r8 3 rfl (by decide)))))

def zeroed (base : Address) (next : Site) (s : Cpu) (r : GPR) : Cpu :=
  let flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
  let oracle := {s.oracle with cursor := s.oracle.cursor+1}
  {s with rip := sitePC base next, regs := s.regs.set r 0, flags, oracle}

theorem zero_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .xor .d (.reg r) (.reg r),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [marked initial.rip i] (zeroed initial.rip j s r) := by
  apply retire_at entry cursor
  · rw [op,step_xor_reg_reg .d r r cursor.live,cursor.pc,site_add _ i j _ edge]
    simp [zeroed,Value.writeView,Value.trunc,Flags.logic]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

theorem count_elements {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 12 s) (location : s.regs.rbx = stateAddress initial)
    (sp : s.regs.rsp = frame initial)
    (storedImage : ImageLoaded initial.rip (s.mem.writeN (frame initial) (s.mem.readSize .q (countAddress initial)) 8)) :
    let ct := s.mem.readSize .q (countAddress initial)
    let a := movePC s .rax ct (sitePC initial.rip 13)
    let b := {a with rip := sitePC initial.rip 14, mem := s.mem.writeN (frame initial) ct 8}
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 12,7,some (countAddress initial,8),none⟩,
       .caller ⟨sitePC initial.rip 13,4,none,some (frame initial,8)⟩,marked initial.rip 14]
      (zeroed initial.rip 15 b .r15) := by
  let ct := s.mem.readSize .q (countAddress initial)
  let a := movePC s .rax ct (sitePC initial.rip 13)
  let b := {a with rip := sitePC initial.rip 14, mem := s.mem.writeN (frame initial) ct 8}
  let addr : Ea := {base := some .rbx,disp := 496}
  let slot : Ea := {base := some .rsp}
  have read : addr.addr s (s.rip+BitVec.ofNat 64 7) = countAddress initial := by
    simp [addr,Ea.addr,Ea.offset,Regs.get,location,countAddress,countOffset]
  have write : slot.addr a (a.rip+BitVec.ofNat 64 4) = frame initial := by
    simp [slot,Ea.addr,Ea.offset,Regs.get,a,movePC,Regs.set,sp]
  have load := word_read_at (j:=13) entry cursor .rax addr (countAddress initial) 7 rfl rfl read (by decide)
  have atStore : Cursor initial.rip 13 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have store := word_write_at (j:=14) entry atStore .rax slot (frame initial) 4 rfl rfl write (by decide)
  have atZero : Cursor initial.rip 14 b := ⟨storedImage,cursor.live,rfl⟩
  have zero := zero_at (j:=15) entry atZero .r15 3 rfl (by decide)
  exact load.append (store.append zero)

end Discv5.EntrySet.X86_64
