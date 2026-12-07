import Proofs.Discv5WakeupX86_64Initial

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

def callSetup (base : Address) (s : Cpu) : Cpu :=
  let a := update s .rdi s.regs.r15 (sitePC base 26)
  let b := update a .rsi kind (sitePC base 27)
  update b .rdx (BitVec.ofNat 64 length) (sitePC base 28)

def invoked (base : Address) (s : Cpu) : Cpu :=
  let u := callSetup base s
  {u with
    regs := u.regs.set .rsp (s.regs.rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.rsp - 8#64) (actionResume base)
    rip := actionPC base}

def invokeTrace (base sp : Address) : List Access :=
  [plain base 25, plain base 26, plain base 27, writing base 28 (sp - 8#64) 8]

theorem invoke {base stop : Address} {s : Cpu} (cursor : Cursor base stop 25 s)
    (valid : canonical (actionPC base) = true) :
    Replay base stop s (invokeTrace base s.regs.rsp) (invoked base s) ∧
      (invoked base s).rip = actionPC base ∧ (invoked base s).ms = none ∧
      (invoked base s).regs.rsp = s.regs.rsp - 8#64 ∧
      (invoked base s).mem = s.mem.writeSize .q (s.regs.rsp - 8#64) (actionResume base) ∧
      (invoked base s).regs.rdi = s.regs.r15 ∧
      (invoked base s).regs.rsi = kind ∧ (invoked base s).regs.rdx = BitVec.ofNat 64 length ∧
      (invoked base s).regs.rbp = s.regs.rbp ∧ SystemPreserved s (invoked base s) := by
  obtain ⟨first, at26⟩ := cursor.move (j:=26) .rdi .r15 3 rfl rfl
  obtain ⟨second, at27⟩ := at26.immediate (j:=27) .rsi 6 5 rfl rfl rfl
  obtain ⟨third, at28⟩ := at27.immediate (j:=28) .rdx 24 5 rfl rfl rfl
  let u := callSetup base s
  change Cursor base stop 28 u at at28
  have code : instructions[(28 : Site).val]! = ⟨.call (.rel (-10893#64)), 5⟩ := rfl
  have effect : step instructions[(28 : Site).val]! u = invoked base s := by
    have can : canonical (u.rip + BitVec.ofNat 64 5 + (-10893#64)) = true := by
      rw [at28.pc, action_target]
      exact valid
    rw [code, step_call_rel (-10893#64) at28.live can, at28.pc, action_target, adjacent _ 28 29 5 rfl]
    rfl
  have last := at28.one effect (event := writing base 28 (s.regs.rsp - 8#64) 8)
    (by
      unfold writing plain
      rw [code]
      change (⟨u.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ : Access) = _
      rw [at28.pc])
  exact ⟨first.append (second.append (third.append last)), rfl, cursor.live, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl,rfl,rfl,rfl⟩⟩

def expectedDeadline (s : Cpu) : Address := earliest (pingTime s) (refreshTime s) (requests s)

theorem initial_minimum_reference (s : Cpu) :
    initialMinimum s = (if refreshTime s ≠ 0 && refreshTime s < pingTime s then refreshTime s else pingTime s) := by
  unfold initialMinimum chooseEarlier
  by_cases zero : refreshTime s = 0#64 <;> simp [zero, BitVec.lt_def]

def beforeActionTrace (base : Address) (s : Cpu) : List Access :=
  initialTrace base s ++ [plain base 15, plain base 16] ++
    scanTrace base (requestBase s) s.mem 32 ++ invokeTrace base s.regs.rsp

theorem invoke_from_start {base stop : Address} {s : Cpu} (cursor : Cursor base stop 7 s)
    (canRefresh : canonical (sitePC base 15) = true)
    (canSkip : canonical (sitePC base 22) = true) (canLoop : canonical (sitePC base 17) = true)
    (canAction : canonical (actionPC base) = true) :
    ∃ t, Replay base stop s (beforeActionTrace base s) t ∧ t.rip = actionPC base ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp - 8#64 ∧ t.mem = s.mem.writeSize .q (s.regs.rsp - 8#64) (actionResume base) ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = kind ∧ t.regs.rdx = BitVec.ofNat 64 length ∧
      t.regs.rbp = expectedDeadline s ∧ SystemPreserved s t := by
  obtain ⟨p, initial, at15, m, state, scratch, sp, wake, sys⟩ := read_initial cursor canRefresh
  obtain ⟨q, setup, at17, m', slots, count, wake', scratch', sp', sys'⟩ := scan_entry at15
  obtain ⟨r, scan, at25, m'', scratch'', sp'', wake'', sys''⟩ := scan_slots 32 (by decide) at17 count canSkip canLoop
  obtain ⟨edge, pc, live, callSP, callMemory, callInput, callKind, callSize, callWake, finalSys⟩ := invoke at25 canAction
  have address : q.regs.rcx = requestBase s := slots.trans (congrArg (· + 233136) state)
  have memory : r.mem = s.mem := m''.trans (m'.trans m)
  have stack : r.regs.rsp = s.regs.rsp := sp''.trans (sp'.trans sp)
  rw [address, m', m] at scan
  rw [stack] at edge callSP callMemory
  have selected : r.regs.rbp = expectedDeadline s := by
    rw [wake'', address, m', m, wake', wake, initial_minimum_reference]
    rfl
  exact ⟨_, by simpa only [beforeActionTrace, List.append_assoc] using initial.append (setup.append (scan.append edge)),
    pc, live, callSP, callMemory.trans (congrArg (fun mem : Mem => mem.writeSize .q (s.regs.rsp - 8#64) (actionResume base)) memory),
    callInput.trans (scratch''.trans (scratch'.trans scratch)), callKind, callSize, callWake.trans selected, sys.trans (sys'.trans (sys''.trans finalSys))⟩

end Discv5.Wakeup.X86_64
