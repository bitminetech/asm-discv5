import Proofs.Discv5WakeupX86_64Scalar

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

def atRegister (r : GPR) (off : Address) : Ea := {base := some r, disp := off}

theorem effective (s : Cpu) (r : GPR) (off next : Address) :
    (atRegister r off).addr s next = s.regs.get r + off := by
  simp [atRegister, Ea.addr, Ea.offset]

def marker (s : Cpu) : BitVec 8 := s.mem.read (s.regs.rcx + 124)
def slotTime (s : Cpu) : Address := s.mem.readSize .q (s.regs.rcx + 128)

def markerTest (base : Address) (s : Cpu) : Cpu :=
  {s with
    flags := Flags.sub .b (s.mem.readSize .b (s.regs.rcx + 124)) 0 s.flags,
    rip := sitePC base 18}

private theorem byte_zf (byte : BitVec 8) (flags : Flags) :
    (Flags.sub .b (byte.zeroExtend 64) 0 flags).zf = (byte == 0#8) := by
  have checked : ∀ b : BitVec 8, (Flags.sub .b (b.zeroExtend 64) 0 default).zf = (b == 0#8) := by decide +kernel
  exact checked byte

theorem test_marker {base stop : Address} {s : Cpu} (cursor : Cursor base stop 17 s) :
    Replay base stop s [reading base 17 (s.regs.rcx + 124) 1] (markerTest base s) ∧
      Cursor base stop 18 (markerTest base s) ∧ (markerTest base s).flags.zf = (marker s == 0#8) := by
  let address := atRegister .rcx 124
  have code : instructions[(17 : Site).val]! = ⟨.bin .cmp .b (.mem address) (.imm 0), 4⟩ := rfl
  have whereRead : address.addr s (s.rip + BitVec.ofNat 64 4) = s.regs.rcx + 124 :=
    effective s .rcx 124 _
  have step' : step instructions[(17 : Site).val]! s = markerTest base s := by
    rw [code, step_cmp_mem_imm .b address 0 cursor.live rfl, whereRead, cursor.pc,
      adjacent _ 17 18 4 rfl]
    rfl
  refine ⟨cursor.one step' ?_, cursor.advance rfl rfl rfl, ?_⟩
  · unfold reading plain
    rw [code]
    simp only [observe]
    rw [whereRead, cursor.pc]
  · have low : s.mem.readSize .b (s.regs.rcx + 124) = (marker s).zeroExtend 64 := by
      simp [Mem.readSize, Mem.readN, marker]
    change (Flags.sub .b (s.mem.readSize .b (s.regs.rcx + 124)) 0 s.flags).zf = _
    rw [low]
    exact byte_zf _ _

def advanceTrace (base : Address) : List Access := [plain base 22, plain base 23, plain base 24]
def takeTrace (base address : Address) : List Access :=
  [reading base 19 (address+128) 8, plain base 20, plain base 21]

def roundTrace (base : Address) (s : Cpu) : List Access :=
  [reading base 17 (s.regs.rcx + 124) 1, plain base 18] ++
    (if marker s = 0#8 then [] else takeTrace base s.regs.rcx) ++ advanceTrace base

def advancedSite (s : Cpu) : Site := if s.regs.rdx = 1#64 then 25 else 17

theorem advance_round {base stop : Address} {s : Cpu} (cursor : Cursor base stop 22 s)
    (canLoop : canonical (sitePC base 17) = true) :
    ∃ t, Replay base stop s (advanceTrace base) t ∧ Cursor base stop (advancedSite s) t ∧
      t.mem = s.mem ∧ t.regs.rcx = s.regs.rcx + 152 ∧ t.regs.rdx = s.regs.rdx - 1 ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.r15 = s.regs.r15 ∧ t.regs.rsp = s.regs.rsp ∧ SystemPreserved s t := by
  obtain ⟨a, at23⟩ := cursor.addImmediate (j:=23) .rcx 152 7 rfl rfl
  obtain ⟨b, at24, zero⟩ := at23.decrement (j:=24) .rdx rfl rfl
  obtain ⟨c, goal⟩ := at24.branch (j:=17) (k:=25) .ne (-32) 2 rfl rfl rfl canLoop
  let dropped := decRegister (incremented s .rcx 152 (sitePC base 23)) .rdx (sitePC base 24)
  let chosen : Site := if Cc.ne.eval dropped.flags then 17 else 25
  let result := dropped.setRip (sitePC base chosen)
  change Cursor base stop chosen result at goal
  refine ⟨result, a.append (b.append c), ?_, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl,rfl,rfl,rfl⟩⟩
  have condition : Cc.ne.eval dropped.flags = !(s.regs.rdx == 1#64) := congrArg not zero
  have next : chosen = advancedSite s := by
    unfold chosen advancedSite
    rw [condition]
    by_cases last : s.regs.rdx = 1#64 <;> simp [last]
  exact next ▸ goal

theorem one_round {base stop : Address} {s : Cpu} (cursor : Cursor base stop 17 s)
    (canSkip : canonical (sitePC base 22) = true) (canLoop : canonical (sitePC base 17) = true) :
    ∃ t, Replay base stop s (roundTrace base s) t ∧ Cursor base stop (advancedSite s) t ∧
      t.mem = s.mem ∧ t.regs.rcx = s.regs.rcx + 152 ∧ t.regs.rdx = s.regs.rdx - 1 ∧
      t.regs.r15 = s.regs.r15 ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rbp = (if marker s = 0#8 then s.regs.rbp else chooseEarlier (slotTime s) s.regs.rbp) ∧
      SystemPreserved s t := by
  obtain ⟨test, at18, zf⟩ := test_marker cursor
  obtain ⟨branch, following⟩ := at18.branch (j:=22) (k:=19) .e 14 2 rfl rfl rfl canSkip
  let afterTest := markerTest base s
  let boundary : Site := if Cc.e.eval afterTest.flags then 22 else 19
  let selected := afterTest.setRip (sitePC base boundary)
  have choice : Cc.e.eval afterTest.flags = (marker s == 0#8) := zf
  change Cursor base stop boundary selected at following
  by_cases empty : marker s = 0#8
  · have destination : boundary = 22 := by
      unfold boundary
      rw [choice, empty]
      rfl
    obtain ⟨t, advance, next, memory, address, count, minimum, scratch, sp, sys⟩ :=
      advance_round (destination ▸ following) canLoop
    refine ⟨t, ?_, next, memory, address, count, scratch, sp, ?_, (SystemPreserved.mk (s:=s) (t:=selected) rfl rfl rfl rfl).trans sys⟩
    · simpa [roundTrace, empty, List.append_assoc] using test.append (branch.append advance)
    · exact minimum.trans (if_pos empty).symm
  · have destination : boundary = 19 := by
      unfold boundary
      rw [choice, beq_eq_false_iff_ne.mpr empty]
      rfl
    have at19 : Cursor base stop 19 selected := destination ▸ following
    obtain ⟨load, at20⟩ := at19.load (j:=20) .rax (atRegister .rcx 128) 7 (s.regs.rcx+128)
      rfl rfl rfl (effective selected .rcx 128 _)
    let u := update selected .rax (slotTime s) (sitePC base 20)
    change Cursor base stop 20 u at at20
    obtain ⟨choose, at22⟩ := at20.minimum (j:=21) (k:=22) rfl rfl rfl rfl
    let chosen := update (comparison u u.regs.rax u.regs.rbp (sitePC base 21)) .rbp
      (chooseEarlier u.regs.rax u.regs.rbp) (sitePC base 22)
    obtain ⟨t, advance, next, memory, address, count, minimum, scratch, sp, sys⟩ := advance_round at22 canLoop
    refine ⟨t, ?_, next, memory, address, count, scratch, sp, ?_, (SystemPreserved.mk (s:=s) (t:=chosen) rfl rfl rfl rfl).trans sys⟩
    · simpa [roundTrace, empty, takeTrace, List.append_assoc] using
        test.append (branch.append (load.append (choose.append advance)))
    · exact minimum.trans (if_neg empty).symm

end Discv5.Wakeup.X86_64
