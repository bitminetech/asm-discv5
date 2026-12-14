import Models.Discv5ShellSendX86_64WindowsImage
import Proofs.Discv5BucketX86_64Execute

namespace Discv5.ShellSend.X86_64.Windows

open X86
open Discv5.Bucket.X86_64 (call_effect)

theorem child_call_step (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 78)
    (target : canonical (childPC base) = true) :
    step ⟨.call (.rel (-0x3f3)), 5⟩ s =
      (s.push .q (base + 83)).setRip (childPC base) := by
  have resume : s.rip + 5#64 = base + 83 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have dest : s.rip + 5#64 + -0x3f3 = childPC base := by
    rw [resume, BitVec.add_assoc]
    simp only [childPC, BitVec.sub_eq_add_neg]
    rfl
  rw [call_effect _ _ live (by rwa [dest]), dest, resume]

theorem import_call_step (base : Val) (name : Import) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (callOffset name))
    (target : canonical (thunkPC base name) = true) :
    step ⟨.call (.rel (rel32 name)), 5⟩ s =
      (s.push .q (returnPC base name)).setRip (thunkPC base name) := by
  have resume : s.rip + 5#64 = returnPC base name := by rw [pc]; rfl
  have dest : s.rip + 5#64 + rel32 name = thunkPC base name := by rw [resume]; rfl
  rw [call_effect _ _ live (by rwa [dest]), dest, resume]

theorem jump_import (base : Val) (name : Import) (s : Cpu) (api : Val)
    (live : s.ms = none) (pc : s.rip = thunkPC base name)
    (slot : s.mem.readSize .q (slotPC base name) = api)
    (target : canonical api = true) :
    step (thunkInstr name) s = s.setRip api := by
  have value : s.mem.readSize .q (s.rip + 6#64 + slotDisp name) = api := by rw [pc]; exact slot
  simp [thunkInstr, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.setRipChecked]
  change (if canonical (s.mem.readSize .q (s.rip + 6#64 + slotDisp name)) then _ else _) = _
  rw [value, target]
  simp [Cpu.setRip, live]

end Discv5.ShellSend.X86_64.Windows
