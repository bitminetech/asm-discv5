import Proofs.Discv5ShellCloseX86_64LinuxSteps

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline Discv5.ShellClose.Linux
open Discv5.ENREndpoint.X86_64 (region_offset writeN_frame)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

theorem socket_subset {s : Cpu} {a : Val} (h : (socketRegion s).Contains a) :
    (context s).Contains a := by
  change s.regs.rdi.toNat ≤ a.toNat ∧ a.toNat < s.regs.rdi.toNat + 8 at h
  change s.regs.rdi.toNat ≤ a.toNat ∧ a.toNat < s.regs.rdi.toNat + 64
  omega

theorem store_outside {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) (m : Mem) (a : Val) (outside : ¬ (socketRegion s).Contains a) :
    (m.writeSize .q s.regs.rdi closed).read a = m.read a := by
  apply writeN_frame
  intro i fits eq
  exact outside (eq ▸ region_offset (socketRegion s) entry.slotValid i fits)

def compared (s : Cpu) := testedSocket (loadedSocket s)
def branched (s : Cpu) := selectedPath (compared s)
def stored (s : Cpu) := clearedSocket (branched s)
def argument (s : Cpu) := movedSocket (stored s)
def called (s : Cpu) := setNumber (argument s)
def finishInput (c : CloseCompletion) (s : Cpu) :=
  if found s = closed then branched s else completeClose c (called s)
def result (c : CloseCompletion) (s : Cpu) := returned (zeroStatus (finishInput c s))

def quiet (base : Val) (i : Slot) : Observation := ⟨pcAt base i, width i, i, none, none, none⟩
def trace (s : Cpu) : List Observation :=
  [{quiet s.rip 0 with read := some (s.regs.rdi, 8)}, quiet s.rip 1, quiet s.rip 2] ++
  (if found s = closed then [] else
    [{quiet s.rip 3 with write := some (s.regs.rdi, 8)}, quiet s.rip 4, quiet s.rip 5,
      {quiet s.rip 6 with call := some ⟨3, found s⟩}]) ++
  [quiet s.rip 7, {quiet s.rip 8 with read := some (s.regs.rsp, 8)}]

def finalMemory (s : Cpu) : Mem :=
  if found s = closed then s.mem else s.mem.writeSize .q s.regs.rdi closed

theorem final_outside {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) (a : Val) (outside : ¬ (socketRegion s).Contains a) :
    (finalMemory s).read a = s.mem.read a := by
  unfold finalMemory
  split
  · rfl
  · exact store_outside entry _ _ outside

theorem branch_pc (s : Cpu) :
    (branched s).rip = if found s = closed then pcAt s.rip 7 else pcAt s.rip 3 := by
  unfold branched selectedPath compared
  rw [compare_socket]
  simp [testedSocket, loadedSocket,
    pcAt, offset, offsets, BitVec.add_assoc]
  split <;> rfl

theorem native_prefix {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) (c : CloseCompletion) :
    Replay c s.rip (continuation s) s ((trace s).take 3) (branched s) := by
  have liveA : (loadedSocket s).ms = none := entry.live
  have liveB : (compared s).ms = none := entry.live
  have stableA : CodeStable s (loadedSocket s) := fun _ _ => rfl
  have stableB : CodeStable s (compared s) := fun _ _ => rfl
  have pcA : (loadedSocket s).rip = pcAt s.rip 1 := rfl
  have pcB : (compared s).rip = pcAt s.rip 2 := by
    simp [compared, testedSocket, loadedSocket, pcAt, offset, offsets, BitVec.add_assoc]
  have target : canonical ((compared s).rip + 2 + 17) = true := by
    have place := slotByte entry 7 0 (by decide)
    have executable := (entry.codeGrant _ place).2
    simp only [BitVec.add_zero] at executable
    simpa [compared, testedSocket, loadedSocket, pcAt, offset, offsets, BitVec.add_assoc] using executable
  have pcInitial : s.rip = pcAt s.rip 0 := by simp [pcAt, offset, offsets]
  have read := userStep entry c 0 _ rfl entry.live (fun _ _ => rfl) pcInitial
    (load_effect s entry.live)
  have cmp := userStep (s := loadedSocket s) entry c 1 _ rfl liveA stableA pcA (test_effect _ liveA)
  have select := userStep (s := compared s) entry c 2 _ rfl liveB stableB pcB (select_effect _ liveB target)
  have pref : (trace s).take 3 =
      [{quiet s.rip 0 with read := some (s.regs.rdi, 8)}, quiet s.rip 1, quiet s.rip 2] := by
    by_cases h : found s = closed <;> simp [trace, h]
  rw [pref]
  simpa only [userEvent, quiet, ← pcInitial, pcA, pcB, List.singleton_append] using
    read.append (cmp.append select)

theorem native_close {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) (c : CloseCompletion) (openSlot : found s ≠ closed) :
    Replay c s.rip (continuation s) (branched s)
      [{quiet s.rip 3 with write := some (s.regs.rdi, 8)}, quiet s.rip 4, quiet s.rip 5,
        {quiet s.rip 6 with call := some ⟨3, found s⟩}] (completeClose c (called s)) := by
  have atStore : (branched s).rip = pcAt s.rip 3 := by simp [branch_pc, openSlot]
  have atMove : (stored s).rip = pcAt s.rip 4 := by
    simp [stored, clearedSocket, atStore, pcAt, offset, offsets, BitVec.add_assoc]
    rfl
  have atNumber : (argument s).rip = pcAt s.rip 5 := by
    simp [argument, movedSocket, atMove, pcAt, offset, offsets, BitVec.add_assoc]
    rfl
  have atTrap : (called s).rip = pcAt s.rip 6 := by
    simp [called, setNumber, atNumber, pcAt, offset, offsets, BitVec.add_assoc]
    rfl
  have keepCode : CodeStable s (stored s) := by
    intro a codeByte
    apply store_outside entry
    intro owned
    exact entry.contextApart a codeByte (socket_subset owned)
  have clear := userStep (s := branched s) entry c 3 _ rfl entry.live (fun _ _ => rfl) atStore (clear_effect _ entry.live)
  have move := userStep (s := stored s) entry c 4 _ rfl entry.live keepCode atMove (move_effect _ entry.live)
  have number := userStep (s := argument s) entry c 5 _ rfl entry.live keepCode atNumber (number_effect _ entry.live)
  have trap := trapStep (s := called s) entry c entry.live keepCode atTrap rfl
  have dest : (branched s).regs.rdi = s.regs.rdi := rfl
  have num : (called s).regs.rax = 3 := rfl
  have fd : (called s).regs.rdi = found s := rfl
  simpa only [userEvent, closeEvent, quiet, atStore, atMove, atNumber, atTrap, dest, num, fd,
    List.singleton_append] using clear.append (move.append (number.append trap))

theorem finish_input_pc (c : CloseCompletion) (s : Cpu) :
    (finishInput c s).rip = pcAt s.rip 7 := by
  unfold finishInput
  split
  · simp [branch_pc, *]
  · simp [completeClose, called, setNumber, argument, movedSocket, stored, clearedSocket, branch_pc,
      *, pcAt, offset, offsets, BitVec.add_assoc]
    rfl

theorem finish_input_state (c : CloseCompletion) (s : Cpu) :
    (finishInput c s).ms = s.ms ∧ (finishInput c s).regs.rsp = s.regs.rsp ∧
    (finishInput c s).mem = finalMemory s := by
  unfold finishInput finalMemory
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem finish_return_slot {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) : (finalMemory s).readSize .q s.regs.rsp = continuation s := by
  apply Mem.readN_congr
  intro i fits
  have granted := region_offset (returnSlot s) entry.returnSlotValid i fits
  exact final_outside entry _ (fun inside => entry.returnApart _ granted (socket_subset inside))

theorem native_finish {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) (c : CloseCompletion) :
    Replay c s.rip (continuation s) (finishInput c s)
      [quiet s.rip 7, {quiet s.rip 8 with read := some (s.regs.rsp, 8)}] (result c s) := by
  obtain ⟨live, stack, memory⟩ := finish_input_state c s
  have liveA : (finishInput c s).ms = none := live.trans entry.live
  have liveB : (zeroStatus (finishInput c s)).ms = none := liveA
  have code : CodeStable s (finishInput c s) := by
    intro a inside
    rw [memory]
    exact final_outside entry _ (fun socket => entry.contextApart _ inside (socket_subset socket))
  have atZero := finish_input_pc c s
  have atReturn : (zeroStatus (finishInput c s)).rip = pcAt s.rip 8 := by
    change (finishInput c s).rip + 2 = _
    simp [atZero, pcAt, offset, offsets, BitVec.add_assoc]
    rfl
  have stop : continuation (zeroStatus (finishInput c s)) = continuation s := by
    change (finishInput c s).mem.readSize .q (finishInput c s).regs.rsp = _
    rw [memory, stack]
    exact finish_return_slot entry
  have zero := userStep (s := finishInput c s) entry c 7 _ rfl liveA code atZero (zero_effect _ liveA)
  have target : canonical (continuation (zeroStatus (finishInput c s))) = true := by rw [stop]; exact entry.resume.1
  have effect := return_effect (zeroStatus (finishInput c s)) liveB target
  have codeB : CodeStable s (zeroStatus (finishInput c s)) := code
  have ret := userStep (s := zeroStatus (finishInput c s)) entry c 8 _ rfl liveB codeB atReturn effect
  have retSP : (zeroStatus (finishInput c s)).regs.rsp = s.regs.rsp := stack
  simpa only [userEvent, quiet, atZero, atReturn, retSP, result, List.singleton_append] using zero.append ret

theorem execute {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) (c : CloseCompletion) : Finished c s (result c s) (trace s) := by
  obtain ⟨live, stack, memory⟩ := finish_input_state c s
  refine ⟨?_, ?_⟩
  · have beginning := native_prefix entry c
    have suffix := native_finish entry c
    by_cases openSlot : found s = closed
    · rw [finishInput, if_pos openSlot] at suffix
      simpa [trace, openSlot] using beginning.append suffix
    · have work := native_close entry c openSlot
      rw [finishInput, if_neg openSlot] at suffix
      simpa [trace, openSlot] using beginning.append (work.append suffix)
  · change (finishInput c s).mem.readSize .q (finishInput c s).regs.rsp = _
    rw [memory, stack]
    exact finish_return_slot entry

end Discv5.ShellClose.X86_64.Linux
