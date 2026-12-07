import Proofs.Discv5ShellEndpointX86_64Words

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr.X86_64 (memory sitePC site_add putMem putReg zeroRax clearedRax)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500

def pad (profile : Profile) : Nat := if profile = .macos then 1 else 0
def dispatchPC (profile : Profile) : Nat := 31 + pad profile

def clearedMemory (s : Cpu) : Mem :=
  let a := s.mem.writeSize .q (output s + BitVec.ofNat 64 0) 0
  let b := a.writeSize .q (output s + BitVec.ofNat 64 8) 0
  let c := b.writeSize .q (output s + BitVec.ofNat 64 16) 0
  c.writeSize .q (output s + BitVec.ofNat 64 24) 0

def cleared (s : Cpu) : Cpu :=
  putMem (clearedRax s (sitePC s.rip 2)) (clearedMemory s) (sitePC s.rip 17)

def portLoaded (s : Cpu) : Cpu :=
  putReg (cleared s) .rcx (s.mem.readSize .w (input s + 2#64)) (sitePC s.rip 21)

def byteSwapped (s : Cpu) : Address :=
  (s.mem.read (input s+2#64) ++ s.mem.read (input s+3#64)).zeroExtend 64

def swapped (s : Cpu) : Cpu :=
  let u := portLoaded s
  let (ofBit, next) := u.undefBit
  let p := u.getReg .w .rcx
  { next with
    regs := u.regs.set .rcx (Value.writeView .w u.regs.rcx (byteSwapped s))
    flags := Flags.rotFlags .rol .w p (byteSwapped s) 8 8 ofBit u.flags
    rip := sitePC s.rip 25 }

def portMemory (s : Cpu) : Mem :=
  (clearedMemory s).writeSize .q (output s + BitVec.ofNat 64 0) (byteSwapped s)

def portStored (s : Cpu) : Cpu :=
  putMem (swapped s) (portMemory s) (sitePC s.rip 28)

def dispatched (profile : Profile) (s : Cpu) : Cpu :=
  putReg (portStored s) .rcx (family profile s) (sitePC s.rip (dispatchPC profile))

def prepareTrace (profile : Profile) (s : Cpu) : List Access :=
  [plain s 0 2, writing s 2 3 0 8, writing s 5 4 8 8, writing s 9 4 16 8,
   writing s 13 4 24 8, reading s 17 4 2 2, plain s 21 4, writing s 25 3 0 8,
   if profile = .macos then reading s 28 4 1 1 else reading s 28 3 0 2]

theorem prepare {profile : Profile} {g : Grants} {s : Cpu} (entry : Entry profile g s) :
    Cursor profile s (dispatchPC profile) (dispatched profile s) ∧
      Segment profile s.rip (continuation s) s (prepareTrace profile s) (dispatched profile s) := by
  have start : Cursor profile s 0 s :=
    ⟨by change s.rip = s.rip + 0#64; rw [BitVec.add_zero], entry.running, fun _ _ => rfl⟩
  have z0 : At profile 0 zeroRax := by cases profile <;> decide +kernel
  obtain ⟨c2, l0⟩ := xor_rax entry start z0
  have z1 : At profile 2 ⟨.mov .q (memory .rsi 0) (.reg .rax), 3⟩ := by cases profile <;> decide +kernel
  have z2 : At profile 5 ⟨.mov .q (memory .rsi 8) (.reg .rax), 4⟩ := by cases profile <;> decide +kernel
  have z3 : At profile 9 ⟨.mov .q (memory .rsi 16) (.reg .rax), 4⟩ := by cases profile <;> decide +kernel
  have z4 : At profile 13 ⟨.mov .q (memory .rsi 24) (.reg .rax), 4⟩ := by cases profile <;> decide +kernel
  obtain ⟨c5, l2⟩ := store entry c2 .q (.reg .rax) (.inl ⟨_, rfl⟩) 0 3 rfl (by decide) z1
  obtain ⟨c9, l5⟩ := store entry c5 .q (.reg .rax) (.inl ⟨_, rfl⟩) 8 4 rfl (by decide) z2
  obtain ⟨c13, l9⟩ := store entry c9 .q (.reg .rax) (.inl ⟨_, rfl⟩) 16 4 rfl (by decide) z3
  obtain ⟨c17, l13⟩ := store entry c13 .q (.reg .rax) (.inl ⟨_, rfl⟩) 24 4 rfl (by decide) z4
  have clearedEq : c17.state = cleared s := by
    simp [cleared, clearedMemory, putMem, clearedRax, Cpu.undefBit, Cpu.readOperand, Cpu.getReg]
  have c17' : Cursor profile s 17 (cleared s) := clearedEq ▸ c17
  have zeroed : Segment profile s.rip (continuation s) s
      [plain s 0 2, writing s 2 3 0 8, writing s 5 4 8 8, writing s 9 4 16 8, writing s 13 4 24 8] (cleared s) :=
    clearedEq ▸ l0.append (l2.append (l5.append (l9.append l13)))
  have ld : At profile 17 ⟨.movx .zero .d .w .rcx (memory .rdi 2), 4⟩ := by cases profile <;> decide +kernel
  obtain ⟨c21, l17⟩ := load_zero entry c17' .w 2 4 rfl (by decide) ld
  have loadedEq : c21.state = portLoaded s := by
    unfold portLoaded
    change putReg (cleared s) .rcx (Value.trunc .d (Value.trunc .w _)) _ = _
    rw [narrow_read _ _ .w .w (by decide), narrow_read _ _ .w .d (by decide)]
  have c21' : Cursor profile s 21 (portLoaded s) := loadedEq ▸ c21
  have loaded : Segment profile s.rip (continuation s) (cleared s) [reading s 17 4 2 2] (portLoaded s) :=
    loadedEq ▸ l17
  have rot : At profile 21 portRotate := by cases profile <;> decide +kernel
  have roValue : Flags.rotResult .rol .w ((portLoaded s).getReg .w .rcx) (portLoaded s).flags.cf 8 =
      byteSwapped s := by
    change Flags.rotResult .rol .w (Value.trunc .w (s.mem.readSize .w (input s+2#64))) false 8 = _
    rw [portSwapped]
    unfold byteSwapped
    rw [BitVec.add_assoc]
    rfl
  have rotStep : step portRotate (portLoaded s) = swapped s := by
    have nextPC : (portLoaded s).rip + 4#64 = sitePC s.rip 25 := site_add s.rip 21 4
    simp [portRotate, step, Cpu.stopped, c21'.live, Flags.rotMasked, Flags.rotReduced, swapped,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, nextPC, roValue]
    rfl
  have l21 := at_step entry c21' rot rotStep
    (show observe (portLoaded s) portRotate = plain s 21 4 from rfl)
  have c25 : Cursor profile s 25 (swapped s) := ⟨rfl, entry.running, c21'.frame⟩
  have storeAt : At profile 25 ⟨.mov .q (memory .rsi 0) (.reg .rcx), 3⟩ := by cases profile <;> decide +kernel
  obtain ⟨c28, l25⟩ := store entry c25 .q (.reg .rcx) (.inl ⟨_,rfl⟩) 0 3 rfl (by decide) storeAt
  have swappedValue : (swapped s).regs.rcx = byteSwapped s := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    change (Value.writeView .w (s.mem.readSize .w (input s+2#64)) (byteSwapped s)).getLsbD i = _
    rw [Value.writeView_getLsbD_w]
    split
    · rfl
    · rw [show (s.mem.readSize .w (input s+2#64)).getLsbD i = false from readN_high _ _ 2 _ (by omega)]
      simp [byteSwapped, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
        show ¬ i < 8 by omega, BitVec.getLsbD_of_ge _ _ (show 16 ≤ i by omega), bound]
  have storedEq : c28.state = portStored s := by
    change putMem (swapped s) ((clearedMemory s).writeSize .q (output s+0#64) (Value.trunc .q (swapped s).regs.rcx)) _ = _
    rw [Value.trunc_q, swappedValue]
    rfl
  have c28' : Cursor profile s 28 (portStored s) := storedEq ▸ c28
  have stored : Segment profile s.rip (continuation s) (swapped s) [writing s 25 3 0 8] (portStored s) := storedEq ▸ l25
  have first := zeroed.append (loaded.append (l21.append stored))
  cases profile with
  | linux =>
    obtain ⟨final, f⟩ := load_zero entry c28' .w 0 3 rfl (by decide) (by decide +kernel)
    have eq : final.state = dispatched .linux s := by
      change putReg (portStored s) .rcx (Value.trunc .d (Value.trunc .w (s.mem.readSize .w (input s+0#64)))) _ = _
      rw [BitVec.add_zero, narrow_read _ _ .w .w (by decide), narrow_read _ _ .w .d (by decide)]
      rfl
    exact ⟨eq ▸ final, eq ▸ first.append f⟩
  | windows =>
    obtain ⟨final, f⟩ := load_zero entry c28' .w 0 3 rfl (by decide) (by decide +kernel)
    have eq : final.state = dispatched .windows s := by
      change putReg (portStored s) .rcx (Value.trunc .d (Value.trunc .w (s.mem.readSize .w (input s+0#64)))) _ = _
      rw [BitVec.add_zero, narrow_read _ _ .w .w (by decide), narrow_read _ _ .w .d (by decide)]
      rfl
    exact ⟨eq ▸ final, eq ▸ first.append f⟩
  | macos =>
    obtain ⟨final, f⟩ := load_zero entry c28' .b 1 4 rfl (by decide) (by decide +kernel)
    have eq : final.state = dispatched .macos s := by
      change putReg (portStored s) .rcx (Value.trunc .d (Value.trunc .b (s.mem.readSize .b (input s+1#64)))) _ = _
      rw [narrow_read _ _ .b .b (by decide), narrow_read _ _ .b .d (by decide)]
      rfl
    exact ⟨eq ▸ final, eq ▸ first.append f⟩

end Discv5.ShellEndpoint.X86_64
