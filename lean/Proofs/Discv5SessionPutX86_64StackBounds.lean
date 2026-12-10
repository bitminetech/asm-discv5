import Proofs.Discv5SessionPutX86_64Saved
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 8000

theorem return_spill_separate (s : Cpu)
    (lower : 64 ≤ s.regs.rsp.toNat)
    (upper : s.regs.rsp.toNat + 8 ≤ 2^64) :
    ∀ i < 8, ∀ k < 8, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j := by
  intro i hi k hk j hj equal
  have h := congrArg BitVec.toNat equal
  have natK := spill_nat s lower (n := k + 1) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    natK, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * (k + 1) + j < 2^64 by omega)] at h
  omega

theorem entry_return_abi_from_bounds {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (policy : TerminationPolicy authority g1 g2 stop s)
    (lower : 64 ≤ s.regs.rsp.toNat)
    (upper : s.regs.rsp.toNat + 8 ≤ 2^64) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      t.regs.r15 = s.regs.r15 ∧ t.regs.r14 = s.regs.r14 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.rbx = s.regs.rbx ∧ t.ms = none ∧
      s.mem.readSize .q s.regs.rsp = stop :=
  entry_return_abi policy lower (return_spill_separate s lower upper)

end Discv5.SessionPut.X86_64
