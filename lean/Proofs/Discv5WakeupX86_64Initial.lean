import Proofs.Discv5WakeupX86_64Scan

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

def stateField (scratch : Address) : Address := scratch + 8
def statePointer (s : Cpu) : Address := s.mem.readSize .q (stateField s.regs.rdi)
def pingTime (s : Cpu) : Address := s.mem.readSize .q (statePointer s + 160)
def refreshTime (s : Cpu) : Address := s.mem.readSize .q (statePointer s + 168)
def requestBase (s : Cpu) : Address := statePointer s + 233136
def requests (s : Cpu) : List Request := requestsAt s.mem (requestBase s) 32

def initialTrace (base : Address) (s : Cpu) : List Access :=
  [plain base 7, reading base 8 (stateField s.regs.rdi) 8,
    reading base 9 (statePointer s + 160) 8, reading base 10 (statePointer s + 168) 8,
    plain base 11, plain base 12] ++
    if refreshTime s = 0#64 then [] else [plain base 13, plain base 14]

def initialMinimum (s : Cpu) : Address :=
  if refreshTime s = 0#64 then pingTime s else chooseEarlier (refreshTime s) (pingTime s)

theorem choose_refresh {base stop : Address} {s : Cpu} (cursor : Cursor base stop 11 s)
    (valid : canonical (sitePC base 15) = true) :
    ∃ t, Replay base stop s ([plain base 11, plain base 12] ++
        if s.regs.rax = 0#64 then [] else [plain base 13, plain base 14]) t ∧
      Cursor base stop 15 t ∧ t.mem = s.mem ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.r15 = s.regs.r15 ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbp =
        (if s.regs.rax = 0#64 then s.regs.rbp else chooseEarlier s.regs.rax s.regs.rbp) ∧ SystemPreserved s t := by
  obtain ⟨first, at12, zf⟩ := cursor.testSelf (j:=12) .rax rfl rfl
  obtain ⟨second, next⟩ := at12.branch (j:=15) (k:=13) .e 7 2 rfl rfl rfl valid
  let a := tested s .rax (sitePC base 12)
  let site : Site := if Cc.e.eval a.flags then 15 else 13
  let b := a.setRip (sitePC base site)
  change Cursor base stop site b at next
  have branch : Cc.e.eval a.flags = (s.regs.rax == 0#64) := zf
  by_cases absent : s.regs.rax = 0#64
  · have edge : site = 15 := by unfold site; rw [branch, absent]; rfl
    refine ⟨b, ?_, edge ▸ next, rfl, rfl, rfl, rfl, ?_, ⟨rfl,rfl,rfl,rfl⟩⟩
    · simpa [absent] using first.append second
    · exact (if_pos absent).symm
  · have edge : site = 13 := by unfold site; rw [branch, beq_eq_false_iff_ne.mpr absent]; rfl
    have at13 : Cursor base stop 13 b := edge ▸ next
    obtain ⟨third, at15⟩ := at13.minimum (j:=14) (k:=15) rfl rfl rfl rfl
    refine ⟨_, ?_, at15, rfl, rfl, rfl, rfl, ?_, ⟨rfl,rfl,rfl,rfl⟩⟩
    · simpa [absent] using first.append (second.append third)
    · exact (if_neg absent).symm

theorem read_initial {base stop : Address} {s : Cpu} (cursor : Cursor base stop 7 s)
    (valid : canonical (sitePC base 15) = true) :
    ∃ t, Replay base stop s (initialTrace base s) t ∧ Cursor base stop 15 t ∧
      t.mem = s.mem ∧ t.regs.rbx = statePointer s ∧ t.regs.r15 = s.regs.rdi ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbp = initialMinimum s ∧ SystemPreserved s t := by
  obtain ⟨first, at8⟩ := cursor.move (j:=8) .r15 .rdi 3 rfl rfl
  let a := update s .r15 s.regs.rdi (sitePC base 8)
  obtain ⟨second, at9⟩ := at8.load (j:=9) .rbx (atRegister .r15 8) 4 (stateField s.regs.rdi)
    rfl rfl rfl (effective a .r15 8 _)
  let b := update a .rbx (statePointer s) (sitePC base 9)
  obtain ⟨third, at10⟩ := at9.load (j:=10) .rbp (atRegister .rbx 160) 7 (statePointer s + 160)
    rfl rfl rfl (effective b .rbx 160 _)
  let c := update b .rbp (pingTime s) (sitePC base 10)
  obtain ⟨fourth, at11⟩ := at10.load (j:=11) .rax (atRegister .rbx 168) 7 (statePointer s + 168)
    rfl rfl rfl (effective c .rbx 168 _)
  let d := update c .rax (refreshTime s) (sitePC base 11)
  obtain ⟨t, remaining, final, mem, state, scratch, sp, deadline, sys⟩ := choose_refresh at11 valid
  refine ⟨t, ?_, final, mem, state, scratch, sp, deadline, (SystemPreserved.mk (s:=s) (t:=d) rfl rfl rfl rfl).trans sys⟩
  change Replay base stop d ([plain base 11, plain base 12] ++
    if refreshTime s = 0#64 then [] else [plain base 13, plain base 14]) t at remaining
  simpa only [initialTrace, List.append_assoc] using
    first.append (second.append (third.append (fourth.append remaining)))

theorem Cursor.lea {base stop : Address} {s : Cpu} {i j : Site}
    (cursor : Cursor base stop i s) (dst : GPR) (ea : Ea) (len : Nat)
    (code : instructions[i.val]! = ⟨.lea .q dst ea, len⟩)
    (next : offsets[i.val]! + len = offsets[j.val]!)
    (unlocked : ea.lock = false) (value : Address)
    (effectiveAddress : ea.offset s (s.rip + BitVec.ofNat 64 len) = value) :
    let t := update s dst value (sitePC base j)
    Replay base stop s [plain base i] t ∧ Cursor base stop j t := by
  have effect : step instructions[i.val]! s = update s dst value (sitePC base j) := by
    rw [code, step_lea .q dst ea cursor.live unlocked, effectiveAddress, cursor.pc,
      adjacent _ i j len next]
    simp [update, Value.writeView_q]
  refine ⟨cursor.one effect ?_, cursor.advance rfl rfl rfl⟩
  simp [plain, observe, code, cursor.pc, Discv5.Action.X86_64.observe]

def scanAddressed (base : Address) (s : Cpu) : Cpu :=
  update s .rcx (s.regs.rbx + 233136#64) (sitePC base 16)

def scanCounted (base : Address) (s : Cpu) : Cpu :=
  update (scanAddressed base s) .rdx 32#64 (sitePC base 17)

private theorem scan_first {base stop : Address} {s : Cpu} (cursor : Cursor base stop 15 s) :
    Replay base stop s [plain base 15] (scanAddressed base s) ∧
      Cursor base stop 16 (scanAddressed base s) := by
  apply cursor.lea (j:=16) .rcx (atRegister .rbx 233136) 7 rfl rfl rfl
  simp [atRegister, Ea.offset, Regs.get]

private theorem scan_second {base stop : Address} {s : Cpu}
    (cursor : Cursor base stop 16 (scanAddressed base s)) :
    Replay base stop (scanAddressed base s) [plain base 16] (scanCounted base s) ∧
      Cursor base stop 17 (scanCounted base s) :=
  cursor.immediate (j:=17) .rdx 32#64 5 rfl rfl rfl

private theorem counter_registers (s : Cpu) (slots count firstPC secondPC : Address) :
    let t := update (update s .rcx slots firstPC) .rdx count secondPC
    t.mem = s.mem ∧ t.regs.rcx = slots ∧ t.regs.rdx = count ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r15 = s.regs.r15 ∧ t.regs.rsp = s.regs.rsp ∧ SystemPreserved s t := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩

private theorem scan_registers (base : Address) (s : Cpu) :
    (scanCounted base s).mem = s.mem ∧ (scanCounted base s).regs.rcx = s.regs.rbx + 233136#64 ∧
    (scanCounted base s).regs.rdx = 32#64 ∧ (scanCounted base s).regs.rbp = s.regs.rbp ∧
    (scanCounted base s).regs.r15 = s.regs.r15 ∧
    (scanCounted base s).regs.rsp = s.regs.rsp ∧ SystemPreserved s (scanCounted base s) :=
  counter_registers s (s.regs.rbx + 233136#64) 32#64 (sitePC base 16) (sitePC base 17)

theorem scan_entry {base stop : Address} {s : Cpu} (cursor : Cursor base stop 15 s) :
    ∃ t, Replay base stop s [plain base 15, plain base 16] t ∧ Cursor base stop 17 t ∧
      t.mem = s.mem ∧ t.regs.rcx = s.regs.rbx + 233136#64 ∧ t.regs.rdx = 32#64 ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.r15 = s.regs.r15 ∧ t.regs.rsp = s.regs.rsp ∧ SystemPreserved s t := by
  obtain ⟨first, next⟩ := scan_first cursor
  obtain ⟨second, finish⟩ := scan_second next
  have path : Replay base stop s [plain base 15, plain base 16] (scanCounted base s) :=
    Replay.append (head:=[plain base 15]) (tail:=[plain base 16]) first second
  exact ⟨scanCounted base s, path, finish, scan_registers base s⟩

end Discv5.Wakeup.X86_64
