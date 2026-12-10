import Proofs.Discv5SetEndpointX86_64Stack

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 5500

def reserve (base : Address) (s : Cpu) : Cpu :=
  {s with rip := sitePC base 7, regs := s.regs.set .rsp (s.regs.rsp-24#64), flags := Flags.sub .q s.regs.rsp 24 s.flags}

theorem reserve_at {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 6 s) :
    Replay g initial.rip (continuation initial) s [marked initial.rip 6] (reserve initial.rip s) := by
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
  movePC a .rbp s.regs.rsi (sitePC base 9)

theorem arrange {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 7 s) :
    Replay g initial.rip (continuation initial) s ([7,8].map (marked initial.rip))
      (arranged initial.rip s) := by
  let a := movePC s .rbx s.regs.rdi (sitePC initial.rip 8)
  have ca : Cursor initial.rip 8 a := ⟨cursor.loaded,cursor.live,rfl⟩
  exact (move_at (j:=8) entry cursor .rbx .rdi 3 rfl (by decide)).append
    (move_at (j:=9) entry ca .rbp .rsi 3 rfl (by decide))

def zeroed (base : Address) (next : Site) (s : Cpu) (r : GPR) : Cpu :=
  let flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
  let oracle := {s.oracle with cursor := s.oracle.cursor+1}
  {s with rip := sitePC base next, regs := s.regs.set r 0, flags, oracle}

theorem zero_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .xor .d (.reg r) (.reg r),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay g initial.rip (continuation initial) s [marked initial.rip i] (zeroed initial.rip j s r) := by
  apply retire_at entry cursor
  · rw [op,step_xor_reg_reg .d r r cursor.live,cursor.pc,site_add _ i j _ edge]
    simp [zeroed,Value.writeView,Value.trunc,Flags.logic]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

def prologueEvents (s : Cpu) : List Event :=
  saveTrace s 6 ++ [marked s.rip 6, marked s.rip 7, marked s.rip 8, marked s.rip 9]

theorem prologue {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t, Replay g s.rip (continuation s) s (prologueEvents s) t ∧
      Cursor s.rip 10 t ∧ t.regs.rbx = s.regs.rdi ∧ t.regs.rbp = s.regs.rsi ∧
      t.regs.rsp = s.regs.rsp - 72#64 ∧ t.regs.r15 = 0#64 ∧
      (∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a) ∧
      (∀ i < 6, t.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]!) ∧
      t.flags.df = s.flags.df := by
  obtain ⟨u,head,cu,saved⟩ := save_prefix entry 6 (by decide)
  let v := reserve s.rip u
  have cv : Cursor s.rip 7 v := ⟨cu.loaded,cu.live,rfl⟩
  let w := arranged s.rip v
  have cw : Cursor s.rip 9 w := ⟨cu.loaded,cu.live,rfl⟩
  let t := zeroed s.rip 10 w .r15
  have ct : Cursor s.rip 10 t := ⟨cu.loaded,cu.live,rfl⟩
  refine ⟨t, ?_, ct, ?_, ?_, ?_, ?_, saved.outside, saved.words, ?_⟩
  · have a := reserve_at entry cu
    have b := arrange entry cv
    have c := zero_at (j:=10) entry cw .r15 3 rfl (by decide)
    simpa only [prologueEvents,List.append_assoc] using head.append (a.append (b.append c))
  · simp [t,zeroed,w,arranged,v,reserve,movePC,saved.regs,Regs.set]
  · simp [t,zeroed,w,arranged,v,reserve,movePC,saved.regs,Regs.set]
  · simp [t,zeroed,w,arranged,v,reserve,movePC,saved.regs,Regs.set]
    rw [BitVec.sub_sub]
    rfl
  · rfl
  · simpa [t,zeroed,w,arranged,v,reserve,movePC,Flags.logic,Flags.fromResult,Flags.sub] using
      congrArg Flags.df saved.flags

end Discv5.SetEndpoint.X86_64
