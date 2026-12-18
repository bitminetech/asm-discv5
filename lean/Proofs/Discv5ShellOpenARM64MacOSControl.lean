import Proofs.Discv5ShellOpenARM64MacOSInitialize

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

abbrev Path.state (_p : Path s c t u v i n effects) : State := u

theorem Path.cond (p : Path s c t u v i n effects) (e : Entry ep s)
    (code : CondCode) (jump : Address) (j : Slot) (take : Bool)
    (encoding : decoded i = some (.bCond code jump))
    (holds : ConditionHolds code u.pstate = take)
    (offset : BitVec.ofNat 64 (i.val * 4) + (if take then jump else 4#64) =
      BitVec.ofNat 64 (j.val * 4)) (publicChoice : branchTaken (layout s) c.replies i = take) :
    Path s c t (u.setPC (pcAt s.pc j)) v j (n+1) effects := by
  have step : (userProgram s.pc).evalInst (.bCond code jump) u = u.setPC (pcAt s.pc j) := by
    have target : u.pc + (if take then jump else 4#64) = pcAt s.pc j := by
      rw [p.pc, pcAt, BitVec.add_assoc, offset]; rfl
    change (if ConditionHolds code u.pstate then u.setPC (u.pc + jump) else u.advancePC) = _
    rw [holds, ← target]
    cases take <;> rfl
  exact p.extend e encoding (by intro bad; cases bad) step
    (p.work.same rfl p.work.running rfl rfl rfl rfl) rfl (progress := by
      change pcAt s.pc j = u.pc + (if branchTaken (layout s) c.replies i then jump else 4#64)
      rw [publicChoice, p.pc, pcAt, pcAt, BitVec.add_assoc, offset])

def compareTag (u : State) (tag imm : Address) : State :=
  (u.setPState (AddWithCarry64 tag (~~~imm) true).2).advancePC

theorem Path.cmp (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot)
    (tag : Address) (imm : BitVec 12)
    (encoding : decoded i = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) imm false))
    (value : u.readReg64 (.gpr 9) = tag)
    (adjacent : i.val * 4 + 4 = j.val * 4) :
    Path s c t (compareTag u tag (imm.zeroExtend 64)) v j (n + 1) effects := by
  subst tag
  exact p.next e j _ encoding (by intro bad; cases bad)
    rfl rfl rfl rfl rfl rfl rfl rfl adjacent

theorem Path.jump (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot)
    (jump : Address) (encoding : decoded i = some (.b jump))
    (offset : BitVec.ofNat 64 (i.val * 4) + jump = BitVec.ofNat 64 (j.val * 4)) :
    Path s c t (u.setPC (pcAt s.pc j)) v j (n+1) effects := by
  have step : (userProgram s.pc).evalInst (.b jump) u = u.setPC (pcAt s.pc j) := by
    change u.setPC (u.pc + jump) = _
    rw [p.pc, pcAt, BitVec.add_assoc, offset]; rfl
  exact p.extend e encoding (by intro bad; cases bad) step
    (p.work.same rfl p.work.running rfl rfl rfl rfl) rfl (progress := by
      change pcAt s.pc j = u.pc + jump
      rw [p.pc, pcAt, pcAt, BitVec.add_assoc, offset])

theorem Path.weaken {m : Nat} (p : Path s c t u v i n effects) (le : n ≤ m) :
    Path s c t u v i m effects := by
  obtain ⟨tr, r, bound⟩ := p.run
  exact ⟨p.work, p.pc, tr, r, Nat.le_trans bound le⟩

omit host in
theorem moved (base : Address) (s : State) (dst src : Reg) :
    (userProgram base).evalInst (.logicalShift .W64 .ORR dst .xzr src .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 src)).advancePC := by
  change (s.writeReg64 dst (0#64 ||| (s.readReg64 src <<< (0 : Nat)))).advancePC = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

end Discv5.ShellOpen.ARM64.MacOS
