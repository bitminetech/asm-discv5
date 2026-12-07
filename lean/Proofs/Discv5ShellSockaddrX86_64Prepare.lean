import Proofs.Discv5ShellSockaddrX86_64Transfer

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def tagLoaded (s : Cpu) : Cpu := putReg s .r8 (tag s) (sitePC s.rip 4)

def portWord (s : Cpu) : Address := s.mem.readSize .w (input s)

def portLoaded (s : Cpu) : Cpu :=
  putReg (tagLoaded s) .r9 (Value.writeView .d s.regs.r9 (Value.zext .w (portWord s))) (sitePC s.rip 8)

def portRotated (s : Cpu) : Cpu :=
  let t := portLoaded s
  let a := t.getReg .w .r9
  let result := Flags.rotResult .rol .w a t.flags.cf 8
  let (ofBit, u) := t.undefBit
  { u with
    regs := t.regs.set .r9 (Value.writeView .w t.regs.r9 result)
    flags := Flags.rotFlags .rol .w a result 8 8 ofBit t.flags
    rip := sitePC s.rip 13 }

def preparedRegisters (s : Cpu) : Cpu := clearedRax (portRotated s) (sitePC s.rip 15)

def reversedPort (s : Cpu) : Address := (preparedRegisters s).getReg .w .r9

def clearedMemory (s : Cpu) : Mem :=
  let a := s.mem.writeSize .q (output s + BitVec.ofNat 64 0) 0
  let b := a.writeSize .q (output s + BitVec.ofNat 64 8) 0
  let c := b.writeSize .q (output s + BitVec.ofNat 64 16) 0
  c.writeSize .q (output s + BitVec.ofNat 64 24) 0

def cleared (s : Cpu) : Cpu := putMem (preparedRegisters s) (clearedMemory s) (sitePC s.rip 30)

def prepareTrace (s : Cpu) : List Access :=
  [reading s 0 4 8 8, reading s 4 4 0 2, plain s 8 5, plain s 13 2,
   writing s 15 3 0 8, writing s 18 4 8 8, writing s 22 4 16 8, writing s 26 4 24 8]

theorem prepare {profile : Profile} {g : Grants} {s : Cpu} (entry : Entry profile g s) :
    Cursor profile s 30 (cleared s) ∧
      Segment profile s.rip (continuation s) s (prepareTrace s) (cleared s) := by
  have first : Cursor profile s 0 s :=
    ⟨by change s.rip = s.rip + 0#64; rw [BitVec.add_zero], entry.running, fun _ _ => rfl⟩
  have firstAt : At profile 0 ⟨.mov .q (.reg .r8) (memory .rdi 8), 4⟩ := by
    cases profile <;> decide +kernel
  obtain ⟨one, l0⟩ := load entry first .r8 .q 8 4 rfl (by decide) firstAt
  change Cursor profile s 4 (tagLoaded s) at one
  change Segment profile s.rip (continuation s) s [reading s 0 4 8 8] (tagLoaded s) at l0
  have portStep : step ⟨.movx .zero .d .w .r9 (memory .rdi 0), 4⟩ (tagLoaded s) = portLoaded s := by
    let ea : Ea := {base := some .rdi, disp := 0#64}
    change step ⟨.movx .zero .d .w .r9 (.mem ea), 4⟩ (tagLoaded s) = _
    rw [step_movx_memsrc _ _ _ _ _ one.live rfl]
    have address : ea.addr (tagLoaded s) ((tagLoaded s).rip + BitVec.ofNat 64 4) = input s := by
      simp [ea, Ea.addr, Ea.offset, tagLoaded, putReg, input, Regs.get, Regs.set]
    rw [address, one.pc, site_add]
    rfl
  have moveAt : At profile 4 ⟨.movx .zero .d .w .r9 (memory .rdi 0), 4⟩ := by
    cases profile <;> decide +kernel
  have l4 := at_step entry one moveAt portStep
    (show observe (tagLoaded s) ⟨.movx .zero .d .w .r9 (memory .rdi 0), 4⟩ = reading s 4 4 0 2 from by
      simp [observe, memory, Ea.addr, Ea.offset, tagLoaded, putReg, reading, input, Regs.get, Regs.set])
  have two : Cursor profile s 8 (portLoaded s) := ⟨rfl, entry.running, fun _ _ => rfl⟩
  have rotateStep : step portRotate (portLoaded s) = portRotated s := by
    have atPC : (portLoaded s).rip + BitVec.ofNat 64 5 = sitePC s.rip 13 := site_add s.rip 8 5
    simp [portRotate, step, Cpu.stopped, two.live, Flags.rotMasked, Flags.rotReduced, portRotated,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, atPC, Cpu.undefBit] <;> rfl
  have rotateAt : At profile 8 portRotate := by cases profile <;> decide +kernel
  have l8 := at_step entry two rotateAt rotateStep rfl
  have three : Cursor profile s 13 (portRotated s) := ⟨rfl, entry.running, fun _ _ => rfl⟩
  have xorAt : At profile 13 zeroRax := by cases profile <;> decide +kernel
  obtain ⟨four, l13⟩ := xor_rax entry three xorAt
  have st0 : At profile 15 ⟨.mov .q (memory .rdx 0) (.reg .rax), 3⟩ := by cases profile <;> decide +kernel
  have st8 : At profile 18 ⟨.mov .q (memory .rdx 8) (.reg .rax), 4⟩ := by cases profile <;> decide +kernel
  have st16 : At profile 22 ⟨.mov .q (memory .rdx 16) (.reg .rax), 4⟩ := by cases profile <;> decide +kernel
  have st24 : At profile 26 ⟨.mov .q (memory .rdx 24) (.reg .rax), 4⟩ := by cases profile <;> decide +kernel
  obtain ⟨five, l15⟩ := store entry four .q (.reg .rax) (.inl ⟨.rax, rfl⟩) 0 3 rfl (by decide) st0
  obtain ⟨six, l18⟩ := store entry five .q (.reg .rax) (.inl ⟨.rax, rfl⟩) 8 4 rfl (by decide) st8
  obtain ⟨seven, l22⟩ := store entry six .q (.reg .rax) (.inl ⟨.rax, rfl⟩) 16 4 rfl (by decide) st16
  obtain ⟨eight, l26⟩ := store entry seven .q (.reg .rax) (.inl ⟨.rax, rfl⟩) 24 4 rfl (by decide) st24
  have normalized : eight.state = cleared s := by
    simp [cleared, clearedMemory, putMem, preparedRegisters, clearedRax, Cpu.undefBit,
      Cpu.readOperand, Cpu.getReg, Regs.get_set_same] <;> rfl
  have whole := l0.append (l4.append (l8.append (l13.append (l15.append (l18.append (l22.append l26))))))
  exact ⟨normalized ▸ eight, normalized ▸ whole⟩

end Discv5.ShellSockaddr.X86_64
