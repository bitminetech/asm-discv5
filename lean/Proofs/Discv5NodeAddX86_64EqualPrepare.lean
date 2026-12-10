import Proofs.Discv5NodeAddX86_64Restore

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

theorem Cursor.loadAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (dst : GPR) (ea : Ea) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem ea), len⟩) (unlocked : ea.lock = false)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let address := ea.addr s (s.rip + BitVec.ofNat 64 len)
    let t := movePC s dst (s.mem.readSize .q address) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i, len, some (address, 8), none⟩] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = movePC s dst (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) (sitePC initial.rip j) := by
    rw [op, step_mov_reg_mem .q dst ea start.live unlocked, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i, len, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩ := by
    rw [op]
    change (⟨s.rip, len, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩ : Access) = _
    rw [start.pc]
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

def addRegister (s : Cpu) (dst : GPR) (amount pc : Address) : Cpu :=
  {s with
    regs := s.regs.set dst (s.regs.get dst + amount)
    flags := Flags.add .q (s.regs.get dst) amount s.flags
    rip := pc}

theorem Cursor.addAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (dst : GPR) (amount : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin .add .q (.reg dst) (.imm amount), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := addRegister s dst amount (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = addRegister s dst amount (sitePC initial.rip j) := by
    rw [op, Discv5.Bucket.X86_64.immediate_add _ _ _ _ start.live, start.pc, site_add _ i j _ next]
    simp [addRegister, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

theorem Cursor.immAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (dst : GPR) (value : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .d (.reg dst) (.imm value), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (Value.trunc .d value) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = movePC s dst (Value.trunc .d value) (sitePC initial.rip j) := by
    rw [op, step_mov_reg_imm .d dst value start.live, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

def acceptedState (initial child : Cpu) : Cpu :=
  (testRax child (sitePC initial.rip ⟨14, by decide⟩)).setRip (sitePC initial.rip ⟨15, by decide⟩)

def equalArg1 (initial child : Cpu) : Cpu :=
  let s := acceptedState initial child
  movePC s .rdi (s.mem.readSize .q (({base := some .r15, disp := 8} : Ea).addr s (s.rip + 4#64))) (sitePC initial.rip ⟨16, by decide⟩)
def equalArg2 (initial child : Cpu) : Cpu :=
  addRegister (equalArg1 initial child) .rdi 72 (sitePC initial.rip ⟨17, by decide⟩)
def equalArg3 (initial child : Cpu) : Cpu :=
  movePC (equalArg2 initial child) .rsi (equalArg2 initial child).regs.rbx (sitePC initial.rip ⟨18, by decide⟩)
def equalArg4 (initial child : Cpu) : Cpu :=
  movePC (equalArg3 initial child) .rdx (Value.trunc .d 32) (sitePC initial.rip ⟨19, by decide⟩)

theorem equal_prepare {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (accepted : child.regs.rax ≠ 0#64) :
    ∃ events, Replay initial.rip (continuation initial) child events (equalArg4 initial child) ∧
      Cursor initial ⟨19, by decide⟩ (equalArg4 initial child) ∧ events.length = 6 := by
  have tested := endpoint_result_test entry run
  have branch := endpoint_decision entry run
  simp only [accepted] at branch
  have branchPath := branch.1
  have branchCursor := branch.2
  change Cursor initial ⟨15, by decide⟩ (acceptedState initial child) at branchCursor
  have ⟨a, ac⟩ := branchCursor.loadAt (j := ⟨16, by decide⟩) entry .rdi {base := some .r15, disp := 8} 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨16, by decide⟩ (equalArg1 initial child) at ac
  have ⟨b, bc⟩ := ac.addAt (j := ⟨17, by decide⟩) entry .rdi 72 4 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨17, by decide⟩ (equalArg2 initial child) at bc
  have ⟨c, cc⟩ := bc.moveAt (j := ⟨18, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨18, by decide⟩ (equalArg3 initial child) at cc
  have ⟨d, dc⟩ := cc.immAt (j := ⟨19, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨19, by decide⟩ (equalArg4 initial child) at dc
  exact ⟨_, ((((tested.1.append branchPath).append a).append b).append c).append d, dc, by simp⟩

theorem equal_arguments {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    (equalArg4 initial child).regs.rdi = stateBase initial + 72#64 ∧
    (equalArg4 initial child).regs.rsi = enrBase initial ∧
    (equalArg4 initial child).regs.rdx = 32#64 ∧
    (equalArg4 initial child).regs.rsp = initial.regs.rsp - 88#64 := by
  have regs := endpoint_return_registers initial child run
  have state := endpoint_return_state entry run
  have stack := returned_stack initial child run
  simp [equalArg4, equalArg3, equalArg2, equalArg1, acceptedState, movePC, addRegister,
    testRax, Cpu.setRip, Regs.set, Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask,
    regs.1, regs.2.1, stack, scratchBase] at *
  exact ⟨state, rfl⟩

def equalCallState (initial child : Cpu) : Cpu :=
  ((equalArg4 initial child).push .q (sitePC initial.rip ⟨20, by decide⟩)).setRip (childPC initial.rip .equal)

theorem equal_target (base : Val) :
    sitePC base ⟨19, by decide⟩ + 5#64 + (-8576 : Val) = childPC base .equal := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_equal_call {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (accepted : child.regs.rax ≠ 0#64) :
    Replay initial.rip (continuation initial) (equalArg4 initial child)
      [observe (equalArg4 initial child) (instructionAt ⟨19, by decide⟩)] (equalCallState initial child) := by
  let i : Site := ⟨19, by decide⟩
  obtain ⟨_, _, start, _⟩ := equal_prepare entry run accepted
  have codeMember : childCode initial .equal ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .equal).Contains (childPC initial.rip .equal) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ codeMember)
      (show 0 < childExtent .equal by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .equal) = true :=
    (entry.codeGrant _ codeMember _ position).2
  have effect : step (instructionAt i) (equalArg4 initial child) = equalCallState initial child := by
    change step ⟨.call (.rel (-8576)), 5⟩ (equalArg4 initial child) = _
    have can : canonical ((equalArg4 initial child).rip + 5#64 + (-8576 : Val)) = true := by
      rw [start.pc, equal_target]
      exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ start.live can, start.pc, equal_target]
    have next : sitePC initial.rip ⟨19, by decide⟩ + 5#64 = sitePC initial.rip ⟨20, by decide⟩ := by
      apply site_add
      decide +kernel
    rw [next]
    rfl
  exact start.instruction entry effect rfl

end Discv5.NodeAdd.X86_64
