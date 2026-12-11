import ImportedProofs.Discv5ReseedARM64.Reference

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported

def callOffset : Nat := 100

def words (branch : BitVec 32) : Array (BitVec 32) := #[
  0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5,
  0xa90363f7, 0xa9046bf9, 0xa90573fb, 0xd10183ff,
  0xaa0003f3, 0xd2800b09, 0xf90003e9, 0xd2800309,
  0xf90007e9, 0xd2800809, 0xf9000be9, 0xa9472a69,
  0xa901abe9, 0xa9482a69, 0xa902abe9, 0xa9402829,
  0xa903abe9, 0xa9412829, 0xa904abe9, 0x910003e0,
  0x9101c261, branch, 0x910183ff, 0xa94573fb,
  0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3,
  0xa8c67bfd, 0xd65f03c0
]

def wrapper (base : Word) (branch : BitVec 32) : Program :=
  Program.ofWords base (words branch).toList [("discv5_reseed", base)] noSyscalls

structure CallRelocation (base target : Word) (branch : BitVec 32) : Prop where
  direct : decode branch = some (.bl (target - (base + 100#64)))

def linkState (s : State) (target : Word) : State :=
  (s.writeReg64 .x30 (s.pc + 4#64)).setPC target

theorem branch_instr (base target : Word) (branch : BitVec 32)
    (relocation : CallRelocation base target branch) :
    (words branch)[25]! = branch ∧
      decode ((words branch)[25]!) = some (.bl (target - (base + 100#64))) := by
  exact ⟨rfl, relocation.direct⟩

theorem branch_step (base target : Word) (branch : BitVec 32) (s : State)
    (atCall : s.pc = base + 100#64) (relocation : CallRelocation base target branch) :
    ∃ instruction, decode ((words branch)[25]!) = some instruction ∧
      execInstWithSvc noSyscalls instruction s = linkState s target := by
  refine ⟨_, (branch_instr base target branch relocation).2, ?_⟩
  have dest : s.pc + (target - (base + 100#64)) = target := by
    rw [atCall, BitVec.add_comm, BitVec.sub_add_cancel]
  change (s.writeReg64 .x30 (s.pc + 4#64)).setPC (s.pc + (target - (base + 100#64))) = _
  rw [dest]
  rfl

end Discv5.Reseed.ARM64
