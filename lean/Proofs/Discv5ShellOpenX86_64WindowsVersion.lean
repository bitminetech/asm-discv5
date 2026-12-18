import Proofs.Discv5ShellOpenX86_64WindowsStartup

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

open Discv5.ShellClose.Windows (ResourceState cleanupOutcome)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellReceive.X86_64.Linux (lea load store)
variable {owner : Nat} {r : ResourceState} {old : Option UInt32}

set_option maxRecDepth 5000

open Discv5.ShellEndpoint.X86_64 (low16)

theorem versionTest (ver : BitVec 16) (flags : Flags) :
    (Flags.sub .w (ver.zeroExtend 64) 514 flags).zf = decide (ver = 514) := by
  change (Value.trunc .w (Value.trunc .w (ver.zeroExtend 64 - 514)) == 0#64) = _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, low16, low16]
  simp only [BitVec.truncate, BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64), BitVec.setWidth_eq]
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64), BitVec.setWidth_eq]
  constructor
  · intro h
    have same := congrArg (BitVec.setWidth 16) h
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64), BitVec.setWidth_eq] at same
    rw [show BitVec.setWidth 16 (-(514 : Val)) = -514#16 from rfl] at same
    change ver + -514#16 = 0#16 at same
    rw [← BitVec.sub_eq_add_neg] at same
    have eq := congrArg (· + 514#16) same
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at eq
    exact eq
  · rintro rfl
    rfl

theorem versionBranch (e : Entry g ep s) (bytes : StartupBytes s c flags) {ver : BitVec 16}
    (reply : c.replies.startup = .ok ver) :
    ∃ u, Path ep s c flags u (started ep) 38 28 [entryReceipt s ep c .startup] ∧
      u.flags.zf = decide (ver = 514) ∧ u.regs.r14 = 10092 := by
  obtain ⟨t, p, data, saved⟩ := startupOK e bytes reply
  let u := (t.setFlags (Flags.sub .w (ver.zeroExtend 64) 514 t.flags)).setRip (t.rip + 10)
  refine ⟨u, ?_, versionTest ver t.flags, saved⟩
  refine p.advance e 38 ⟨.bin .cmp .w (.mem {base := some .rsp, disp := 184}) (.imm 514), 10⟩ rfl ?_
    (p.work.same (u := u) p.work.live rfl rfl rfl rfl rfl) (p.stride 38 10 rfl) ?_ ?_ rfl rfl
  · change t.mem.readSize .w (localBase s + 184#64) = _ at data
    simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.readOperand,
      u, Ea.addr, Ea.offset, Regs.get, p.work.stack, Cpu.readMem, data]
    rfl
  · change Access.mk t.rip 10 (some (t.regs.rsp + 0#64 + 184#64, 2)) none = _
    rw [p.pc, BitVec.add_zero, p.work.stack]; rfl
  · exact AccessWithin.readOnly rfl rfl (stackRead e 184 2 (by decide))

theorem versionOK (e : Entry g ep s) (bytes : StartupBytes s c flags)
    (reply : c.replies.startup = .ok 0x202) :
    ∃ u, Path ep s c flags u (started ep) 39 29 [entryReceipt s ep c .startup] := by
  obtain ⟨_, p, test, _⟩ := versionBranch e bytes reply
  exact ⟨_, p.branch e 39 .ne 277 6 false rfl
    (by rw [Cc.eval, test]; rfl) (by unfold next; simp [reply]; rfl)⟩

end Discv5.ShellOpen.X86_64.Windows
