import Models.Discv5ShellSendX86_64MacOSImage
import Proofs.Discv5BucketX86_64Execute

namespace Discv5.ShellSend.X86_64.MacOS

open X86
open Discv5.Bucket.X86_64 (call_effect)

theorem child_call_step (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 76)
    (target : canonical (childPC base) = true) :
    step ⟨.call (.rel (-0x331)), 5⟩ s =
      (s.push .q (base + 81)).setRip (childPC base) := by
  have resume : s.rip + 5#64 = base + 81 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have dest : s.rip + 5#64 + -0x331 = childPC base := by
    rw [resume, BitVec.add_assoc]
    simp only [childPC, BitVec.sub_eq_add_neg]
    rfl
  rw [call_effect _ _ live (by rwa [dest]), dest, resume]

theorem import_call_step (base : Val) (name : Import) (s : Cpu) (value : Val)
    (live : s.ms = none) (pc : s.rip = base + callOffset name)
    (contents : s.mem.readSize .q (slotPC base name) = value)
    (target : canonical value = true) :
    step (importCall name) s = (s.push .q (returnPC base name)).setRip value := by
  have address : s.rip + 6#64 + callDisp name = slotPC base name := by rw [pc]; rfl
  have load : s.mem.readSize .q (s.rip + 6#64 + callDisp name) = value := address ▸ contents
  simp only [importCall, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]
  change (if canonical (s.mem.readSize .q (s.rip + 6#64 + callDisp name)) then
    (s.push .q (s.rip + 6)).setRip (s.mem.readSize .q (s.rip + 6#64 + callDisp name)) else _) = _
  rw [load, target]
  simp [pc, returnPC]

end Discv5.ShellSend.X86_64.MacOS
