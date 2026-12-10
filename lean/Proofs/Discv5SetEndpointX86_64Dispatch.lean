import Proofs.Discv5SetEndpointX86_64Prepare

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6000

theorem word_read_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (dst : GPR) (ea : Ea) (a : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem ea),len⟩) (unlocked : ea.lock = false)
    (eff : ea.addr s (s.rip + BitVec.ofNat 64 len) = a)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay g initial.rip (continuation initial) s [.caller ⟨sitePC initial.rip i,len,some (a,8),none⟩]
      (movePC s dst (s.mem.readSize .q a) (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op, step_mov_reg_mem .q dst ea cursor.live unlocked, eff, cursor.pc, site_add _ i j _ edge]
    simp [movePC, Value.writeView_q]
  · rw [op]
    change (⟨s.rip,len,some (ea.addr s (s.rip + BitVec.ofNat 64 len),8),none⟩ : Access) = _
    rw [eff, cursor.pc]

theorem cmp_imm_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (r : GPR) (value : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin .cmp .q (.reg r) (.imm value),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay g initial.rip (continuation initial) s [marked initial.rip i]
      {s with rip := sitePC initial.rip j, flags := Flags.sub .q (s.regs.get r) value s.flags} := by
  apply retire_at entry cursor
  · rw [op, step_cmp_reg_imm .q r value cursor.live, cursor.pc, site_add _ i j _ edge]
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [Cpu.getReg, Value.trunc, Size.mask, mask]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

def familyLoaded (initial s : Cpu) : Cpu :=
  movePC s .rax (family initial) (sitePC initial.rip 11)

def familyCompared (initial s : Cpu) : Cpu :=
  let u := familyLoaded initial s
  {u with rip := sitePC initial.rip 12, flags := Flags.sub .q (family initial) 4 u.flags}

theorem family_dispatch {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 10 s) (endpoint : s.regs.rbp = (endpointRegion initial).base)
    (outside : ∀ a, ¬(stack initial).Contains a → s.mem.read a = initial.mem.read a) :
    Replay g initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 10,4,some ((endpointRegion initial).base+8#64,8),none⟩,
       marked initial.rip 11] (familyCompared initial s) ∧
      Cursor initial.rip 12 (familyCompared initial s) := by
  have field : s.mem.readSize .q ((endpointRegion initial).base+8#64) = family initial := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply outside
    intro stackHere
    have contained : (endpointRegion initial).Contains ((endpointRegion initial).base+8#64+BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ (by simp [readRegions])) (by change 8+i < 32; omega)
    exact entry.stackApart (endpointRegion initial) (by simp) _ stackHere contained
  let addr : Ea := {base := some .rbp, disp := 8}
  have address : addr.addr s (s.rip+4#64) = (endpointRegion initial).base+8#64 := by
    simp [addr,Ea.addr,Ea.offset,Regs.get,endpoint]
  have first := word_read_at (j:=11) entry cursor .rax addr _ 4 rfl rfl address (by decide)
  have first' : Replay g initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 10,4,some ((endpointRegion initial).base+8#64,8),none⟩]
      (familyLoaded initial s) := by simpa [familyLoaded,field] using first
  have next : Cursor initial.rip 11 (familyLoaded initial s) := ⟨cursor.loaded,cursor.live,rfl⟩
  have second := cmp_imm_at (j:=12) entry next .rax 4 4 rfl (by decide)
  have second' : Replay g initial.rip (continuation initial) (familyLoaded initial s)
      [marked initial.rip 11] (familyCompared initial s) := by
    simpa [familyCompared,familyLoaded,movePC,Regs.get,Regs.set] using second
  exact ⟨first'.append second', ⟨cursor.loaded,cursor.live,rfl⟩⟩

theorem family_branch_four {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 12 (familyCompared initial s)) (four : family initial = 4#64) :
    Replay g initial.rip (continuation initial) (familyCompared initial s) [marked initial.rip 12]
      ((familyCompared initial s).setRip (sitePC initial.rip 13)) := by
  apply branch_at (j:=13) entry cursor .ne 48 2 false rfl
  · change (!(Flags.sub .q (family initial) 4 (familyLoaded initial s).flags).zf) = false
    simp [Discv5.IPLAN.X86_64.sub_zf_q, four]
  · decide

theorem family_branch_other {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 12 (familyCompared initial s)) (other : family initial ≠ 4#64) :
    Replay g initial.rip (continuation initial) (familyCompared initial s) [marked initial.rip 12]
      ((familyCompared initial s).setRip (sitePC initial.rip 23)) := by
  apply branch_at (j:=23) entry cursor .ne 48 2 true rfl
  · change (!(Flags.sub .q (family initial) 4 (familyLoaded initial s).flags).zf) = true
    simp [Discv5.IPLAN.X86_64.sub_zf_q, other]
  · decide

def family6Compared (initial s : Cpu) : Cpu :=
  {s with rip := sitePC initial.rip 24, flags := Flags.sub .q (family initial) 6 s.flags}

theorem family6_compare {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 23 s) (value : s.regs.rax = family initial) :
    Replay g initial.rip (continuation initial) s [marked initial.rip 23] (family6Compared initial s) ∧
      Cursor initial.rip 24 (family6Compared initial s) := by
  have run := cmp_imm_at (j:=24) entry cursor .rax 6 4 rfl (by decide)
  constructor
  · simpa [family6Compared,Regs.get,value] using run
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

theorem family_branch_six {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 24 (family6Compared initial s)) (six : family initial = 6#64) :
    Replay g initial.rip (continuation initial) (family6Compared initial s) [marked initial.rip 24]
      ((family6Compared initial s).setRip (sitePC initial.rip 25)) := by
  apply branch_at (j:=25) entry cursor .ne 111 2 false rfl
  · change (!(Flags.sub .q (family initial) 6 s.flags).zf) = false
    simp [Discv5.IPLAN.X86_64.sub_zf_q, six]
  · decide

theorem family_branch_unknown {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 24 (family6Compared initial s)) (unknown : family initial ≠ 6#64) :
    Replay g initial.rip (continuation initial) (family6Compared initial s) [marked initial.rip 24]
      ((family6Compared initial s).setRip (sitePC initial.rip 51)) := by
  apply branch_at (j:=51) entry cursor .ne 111 2 true rfl
  · change (!(Flags.sub .q (family initial) 6 s.flags).zf) = true
    simp [Discv5.IPLAN.X86_64.sub_zf_q, unknown]
  · decide

end Discv5.SetEndpoint.X86_64
