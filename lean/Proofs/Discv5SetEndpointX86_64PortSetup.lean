import Proofs.Discv5SetEndpointX86_64FirstCall

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6000

def recordResult (s : Cpu) (pc : Address) : Cpu :=
  let value := s.regs.r15 ||| s.regs.rax
  {s with
    regs := s.regs.set .r15 value
    flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}
    rip := pc}

theorem record_result_at {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial) (cursor : Cursor initial.rip i s)
    (op : instructionAt i = ⟨.bin .or .q (.reg .r15) (.reg .rax),3⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]!+3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    Replay g initial.rip (continuation initial) s [marked initial.rip i]
      (recordResult s (sitePC initial.rip j)) ∧
    Cursor initial.rip j (recordResult s (sitePC initial.rip j)) := by
  constructor
  · apply retire_at entry cursor
    · rw [op,step_or_reg_reg .q .r15 .rax cursor.live,cursor.pc,site_add _ i j _ edge]
      have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
      simp [recordResult,Cpu.getReg,Regs.get,Value.trunc,Value.writeView_q,Size.mask,wide]
    · rw [op]
      exact congrArg (fun pc => (⟨pc,3,none,none⟩ : Access)) cursor.pc
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

def ip4PortSetup (initial s : Cpu) : Cpu :=
  let a := recordResult s (sitePC initial.rip 20)
  let b := movePC a .r12 (initial.rip-3720#64) (sitePC initial.rip 21)
  let c := movePC b .r13 3 (sitePC initial.rip 22)
  c.setRip (sitePC initial.rip 34)

theorem ip4_port_setup {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 19 s) :
    Replay g initial.rip (continuation initial) s
      ([19,20,21,22].map (marked initial.rip)) (ip4PortSetup initial s) ∧
    Cursor initial.rip 34 (ip4PortSetup initial s) := by
  let a := recordResult s (sitePC initial.rip 20)
  let b := movePC a .r12 (initial.rip-3720#64) (sitePC initial.rip 21)
  let c := movePC b .r13 3 (sitePC initial.rip 22)
  have ca : Cursor initial.rip 20 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have cb : Cursor initial.rip 21 b := ⟨cursor.loaded,cursor.live,rfl⟩
  have cc : Cursor initial.rip 22 c := ⟨cursor.loaded,cursor.live,rfl⟩
  let key : Ea := {ripRel := true, disp := -3793}
  have address : key.offset a (a.rip+7#64) = initial.rip-3720#64 := by
    simpa [key,Ea.offset,a,recordResult] using (literal_targets initial.rip).2.1
  have first := (record_result_at (j:=20) entry cursor rfl (by decide)).1
  have second := lea_at (j:=21) entry ca .r12 key 7 (initial.rip-3720#64) rfl rfl address (by decide)
  have third := imm_at (j:=22) entry cb .r13 3 6 rfl (by decide)
  have fourth := jump_at (j:=34) entry cc 52 rfl (by decide)
  constructor
  · simpa [ip4PortSetup,a,b,c,Value.trunc,Size.mask] using first.append (second.append (third.append fourth))
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

def ip6PortSetup (initial s : Cpu) : Cpu :=
  let a := recordResult s (sitePC initial.rip 32)
  let b := movePC a .r12 (initial.rip-3712#64) (sitePC initial.rip 33)
  movePC b .r13 4 (sitePC initial.rip 34)

theorem ip6_port_setup {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 31 s) :
    Replay g initial.rip (continuation initial) s
      ([31,32,33].map (marked initial.rip)) (ip6PortSetup initial s) ∧
    Cursor initial.rip 34 (ip6PortSetup initial s) := by
  let a := recordResult s (sitePC initial.rip 32)
  let b := movePC a .r12 (initial.rip-3712#64) (sitePC initial.rip 33)
  have ca : Cursor initial.rip 32 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have cb : Cursor initial.rip 33 b := ⟨cursor.loaded,cursor.live,rfl⟩
  let key : Ea := {ripRel := true, disp := -3839}
  have address : key.offset a (a.rip+7#64) = initial.rip-3712#64 := by
    simpa [key,Ea.offset,a,recordResult] using (literal_targets initial.rip).2.2.2
  have first := (record_result_at (j:=32) entry cursor rfl (by decide)).1
  have second := lea_at (j:=33) entry ca .r12 key 7 (initial.rip-3712#64) rfl rfl address (by decide)
  have third := imm_at (j:=34) entry cb .r13 4 6 rfl (by decide)
  constructor
  · simpa [ip6PortSetup,a,b,Value.trunc,Size.mask] using first.append (second.append third)
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

def portLoaded (initial s : Cpu) : Cpu := movePC s .rsi (port initial) (sitePC initial.rip 35)
def portTested (initial s : Cpu) : Cpu :=
  let u := portLoaded initial s
  {u with
    rip := sitePC initial.rip 36
    flags := Flags.logic .q (port initial) (u.oracle.bits u.oracle.cursor) u.flags
    oracle := {u.oracle with cursor := u.oracle.cursor+1}}

theorem port_read {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 34 s) (endpoint : s.regs.rbp = (endpointRegion initial).base)
    (outside : ∀ a, ¬(stack initial).Contains a → ¬(table initial).Contains a →
      s.mem.read a = initial.mem.read a) :
    Replay g initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 34,4,some ((endpointRegion initial).base,8),none⟩]
      (portLoaded initial s) ∧ Cursor initial.rip 35 (portLoaded initial s) := by
  have field : s.mem.readSize .q (endpointRegion initial).base = port initial := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply outside
    · intro stackHere
      have contained : (endpointRegion initial).Contains ((endpointRegion initial).base+BitVec.ofNat 64 i) :=
        Discv5.Bucket.X86_64.offset_in (entry.readValid _ (by simp [readRegions])) (by change i < 32; omega)
      exact entry.stackApart (endpointRegion initial) (by simp) _ stackHere contained
    · intro tableHere
      have contained : (endpointRegion initial).Contains ((endpointRegion initial).base+BitVec.ofNat 64 i) :=
        Discv5.Bucket.X86_64.offset_in (entry.readValid _ (by simp [readRegions])) (by change i < 32; omega)
      exact entry.tableApart (endpointRegion initial) (by simp) _ tableHere contained
  let addr : Ea := {base := some .rbp, disp := 0}
  have address : addr.addr s (s.rip+4#64) = (endpointRegion initial).base := by
    simp [addr,Ea.addr,Ea.offset,Regs.get,endpoint]
  have first := word_read_at (j:=35) entry cursor .rsi addr _ 4 rfl rfl address (by decide)
  constructor
  · simpa [portLoaded,field] using first
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

theorem port_test {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 35 (portLoaded initial s)) :
    Replay g initial.rip (continuation initial) (portLoaded initial s)
      [marked initial.rip 35] (portTested initial s) ∧
    Cursor initial.rip 36 (portTested initial s) := by
  constructor
  · apply retire_at entry cursor
    · have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
      rw [show instructionAt 35 = ⟨.bin .test .q (.reg .rsi) (.reg .rsi),3⟩ from rfl,
        step_test_reg_reg .q .rsi .rsi cursor.live,cursor.pc,site_add _ 35 36 _ (by decide)]
      simp [portTested,portLoaded,movePC,Regs.get,Regs.set,Cpu.getReg,Value.trunc,Size.mask,wide,BitVec.and_self]
    · exact congrArg (fun pc => (⟨pc,3,none,none⟩ : Access)) cursor.pc
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

theorem port_zero_branch {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 36 (portTested initial s)) (zero : port initial = 0#64) :
    Replay g initial.rip (continuation initial) (portTested initial s) [marked initial.rip 36]
      ((portTested initial s).setRip (sitePC initial.rip 51)) := by
  apply branch_at (j:=51) entry cursor .e 56 2 true rfl
  · change (Flags.logic .q (port initial) _ _).zf = true
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,zero]
  · decide

theorem port_nonzero_branch {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 36 (portTested initial s)) (nonzero : port initial ≠ 0#64) :
    Replay g initial.rip (continuation initial) (portTested initial s) [marked initial.rip 36]
      ((portTested initial s).setRip (sitePC initial.rip 37)) := by
  apply branch_at (j:=37) entry cursor .e 56 2 false rfl
  · change (Flags.logic .q (port initial) _ _).zf = false
    have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,wide,nonzero]
  · decide

def portWidth (value : Address) : Address := if value.toNat < 256 then 1 else 2

def widthCompared (initial s : Cpu) : Cpu :=
  let a := movePC s .r14 2 (sitePC initial.rip 38)
  let b := movePC a .rax 1 (sitePC initial.rip 39)
  {b with rip := sitePC initial.rip 40, flags := Flags.sub .q s.regs.rsi 256 b.flags}

def widthSelected (initial s : Cpu) : Cpu :=
  movePC (widthCompared initial s) .r14 (portWidth s.regs.rsi) (sitePC initial.rip 41)

theorem port_width_setup {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 37 s) :
    Replay g initial.rip (continuation initial) s
      ([37,38,39,40].map (marked initial.rip)) (widthSelected initial s) ∧
    Cursor initial.rip 41 (widthSelected initial s) := by
  let a := movePC s .r14 2 (sitePC initial.rip 38)
  let b := movePC a .rax 1 (sitePC initial.rip 39)
  let c := widthCompared initial s
  have ca : Cursor initial.rip 38 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have cb : Cursor initial.rip 39 b := ⟨cursor.loaded,cursor.live,rfl⟩
  have cc : Cursor initial.rip 40 c := ⟨cursor.loaded,cursor.live,rfl⟩
  have first := imm_at (j:=38) entry cursor .r14 2 6 rfl (by decide)
  have second := imm_at (j:=39) entry ca .rax 1 5 rfl (by decide)
  have third := cmp_imm_at (j:=40) entry cb .rsi 256 7 rfl (by decide)
  have third' : Replay g initial.rip (continuation initial) b [marked initial.rip 39] c := by
    simpa [c,widthCompared,b,a,movePC,Regs.get,Regs.set] using third
  have carry : Cc.b.eval c.flags = decide (s.regs.rsi.toNat < 256) := by
    have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [c,widthCompared,movePC,Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc,Size.mask,wide]
  have fourth : Replay g initial.rip (continuation initial) c [marked initial.rip 40]
      (widthSelected initial s) := by
    apply retire_at entry cc
    · rw [show instructionAt 40 = ⟨.cmov .b .q .r14 (.reg .rax),4⟩ from rfl]
      change (if c.stopped then c else
        (c.setReg .q .r14 (if Cc.b.eval c.flags then c.getReg .q .rax else c.getReg .q .r14)).setRip
          (c.rip+4#64)) = _
      simp only [Cpu.stopped,cc.live,Option.isSome_none,Bool.false_eq_true,if_false]
      rw [carry,cc.pc,site_add _ 40 41 _ (by decide)]
      simp [widthSelected,portWidth,c,widthCompared,movePC,Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,Value.writeView_q]
    · exact congrArg (fun pc => (⟨pc,4,none,none⟩ : Access)) cc.pc
  constructor
  · simpa [widthSelected,widthCompared,b,a,Value.trunc,Size.mask] using
      first.append (second.append (third'.append fourth))
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

def storeSetup (initial s : Cpu) : Cpu :=
  let a := movePC s .rdi s.regs.rsp (sitePC initial.rip 42)
  movePC a .rdx s.regs.r14 (sitePC initial.rip 43)

theorem store_setup {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s) :
    Replay g initial.rip (continuation initial) s
      ([41,42].map (marked initial.rip)) (storeSetup initial s) ∧
    Cursor initial.rip 43 (storeSetup initial s) := by
  let a := movePC s .rdi s.regs.rsp (sitePC initial.rip 42)
  have ca : Cursor initial.rip 42 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have first := move_at (j:=42) entry cursor .rdi .rsp 3 rfl (by decide)
  have second := move_at (j:=43) entry ca .rdx .r14 3 rfl (by decide)
  constructor
  · simpa [storeSetup,a,movePC,Regs.get,Regs.set] using first.append second
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

theorem store_setup_registers (initial s : Cpu) :
    (storeSetup initial s).regs.rdi = s.regs.rsp ∧
    (storeSetup initial s).regs.rsi = s.regs.rsi ∧
    (storeSetup initial s).regs.rdx = s.regs.r14 ∧
    (storeSetup initial s).regs.rsp = s.regs.rsp := by
  simp [storeSetup,movePC,Regs.set]

end Discv5.SetEndpoint.X86_64
