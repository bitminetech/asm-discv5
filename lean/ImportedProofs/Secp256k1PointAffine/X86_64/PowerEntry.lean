import ImportedProofs.Secp256k1PointAffine.X86_64.Replay

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)

def powerEntry (s : Cpu) : Cpu := step powerCall (entryState s)

structure PowerEntered (s t : Cpu) : Prop where
  pc : t.rip = powBase s.rip
  stack : t.regs.get .rsp = s.regs.get .rsp - 128#64
  xy : t.regs.get .rbx = s.regs.get .rdi
  point : t.regs.get .rbp = s.regs.get .rsi
  table : t.regs.get .r15 = s.rip + 0x628#64
  destination : t.regs.get .rdi = s.regs.get .rsp - 120#64
  z : t.regs.get .rsi = s.regs.get .rsi + 64#64
  exponent : t.regs.get .rdx = s.rip + 0x778#64
  modulus : t.regs.get .rcx = s.rip + 0x628#64
  memory : t.mem = (entryState s).mem.writeSize .q (s.regs.get .rsp - 128#64) (s.rip + 0x55#64)
  live : t.ms = none

attribute [local irreducible] entryState

theorem power_entry_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (powBase s.rip) = true) : PowerEntered s (powerEntry s) := by
  have entered := entry_effect s live
  have address : (entryState s).rip + 5#64 + (0x5b : Val) = powBase s.rip := by
    rw [entered.atCall, powBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have next : (entryState s).rip + 5#64 = s.rip + 0x55#64 := by
    rw [entered.atCall, BitVec.add_assoc]
    rfl
  have stack : (entryState s).regs.get .rsp - (8 : Val) = s.regs.get .rsp - 128#64 := by
    rw [entered.stack, BitVec.sub_sub]
    rfl
  unfold powerEntry powerCall
  rw [step_call_rel _ entered.live (by rw [address]; exact target), address, next, stack]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, entered.live⟩
  · rw [Regs.get_set_same]

  all_goals
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    first | exact entered.xy | exact entered.point | exact entered.table | exact entered.destination |
      exact entered.z | exact entered.exponent | exact entered.modulus

def restrictAuthority (s : BorrowScope) (parent : Authority) : Authority where
  readable p := parent.readable p ∧ s.protected p
  writable p := parent.writable p ∧ s.exclusive p
  executable p := parent.executable p ∧ s.protected p

theorem restrict_authority_within (s : BorrowScope) (parent : Authority) :
    AuthorityWithin (restrictAuthority s parent) parent :=
  ⟨fun _ p => p.1, fun _ p => p.1, fun _ p => p.1⟩

end Discv5.Imported.Secp256k1PointAffine.X86_64
