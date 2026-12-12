import Proofs.Discv5ShellCloseX86_64WindowsGrants
import Proofs.Discv5ShellCloseX86_64LinuxPeerMemory

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)

set_option maxRecDepth 7500
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def Outside (a p : Val) (n : Nat) : Prop :=
  ∀ i < n, a ≠ p + BitVec.ofNat 64 i

theorem patchRead (u : Cpu) (a p : Val) (byte : BitVec 8) (safe : Outside a p 8) :
    (patch u a byte).mem.readSize .q p = u.mem.readSize .q p :=
  patch_readN u.mem a p byte 8 safe

theorem patchWrite (u : Cpu) (a p v : Val) (byte : BitVec 8) (safe : Outside a p 8) :
    (patch u a byte).mem.writeSize .q p v = patchMemory (u.mem.writeSize .q p v) a byte :=
  patch_writeN u.mem a p v byte 8 safe

theorem patchStep (u : Cpu) (site : Site) (a : Val) (byte : BitVec 8) (live : u.ms = none)
    (readable : ∀ p n, (observe u site.instruction).reads = some (p,n) → Outside a p n)
    (writable : ∀ p n, (observe u site.instruction).writes = some (p,n) → Outside a p n) :
    observe (patch u a byte) site.instruction = observe u site.instruction ∧
      step site.instruction (patch u a byte) = patch (step site.instruction u) a byte := by
  cases site
  case' wrapper n =>
    obtain ⟨n, fit⟩ := n
    have possible : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 := by change n < 36 at fit; omega
    rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨rfl, ?_⟩
    have memRd : ∀ p, (observe u _).reads = some (p,8) → (patch u a byte).mem.readSize .q p = u.mem.readSize .q p :=
      fun p member => patchRead u a p byte (readable p 8 member)
    have memWr : ∀ p v, (observe u _).writes = some (p,8) → (patch u a byte).mem.writeSize .q p v =
        patchMemory (u.mem.writeSize .q p v) a byte :=
      fun p v member => patchWrite u a p v byte (writable p 8 member)
    first
    | rfl
    | simp [Site.instruction, Site.encoding, chunks, closeThunk, cleanupThunk, decode,
        Discv5.ShellClose.X86_64.MacOS.decode, Discv5.ShellClock.X86_64.Macos.decode,
        observe, displacement, Ea.addr, Ea.offset, Regs.get, BitVec.add_zero] at memRd memWr
      try simp only [patch] at memRd memWr
      simp [Site.instruction, Site.encoding, chunks, closeThunk, cleanupThunk, decode,
        Discv5.ShellClose.X86_64.MacOS.decode, Discv5.ShellClock.X86_64.Macos.decode,
        step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked, Cpu.halt, Cpu.readOperand, Cpu.writeOperand,
        wellFormed2, Operand.isMem, Cpu.readMem, Cpu.writeMem, Cpu.push, Cpu.popValue, Cpu.setFlags,
        Cpu.getReg, Cpu.setReg, Cpu.undefBit, Oracle.draw, Ea.addr, Ea.offset, Regs.get, Regs.set,
        patch, displacement, memRd, memWr] <;>
      try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked])
  all_goals try (first | exact memWr _ _ rfl | exact memRd _ rfl)
  all_goals try (rw [memRd _ rfl])
  all_goals try (split <;> rfl)
  all_goals try (split <;> split <;> simp_all)

end Discv5.ShellClose.X86_64.Windows
