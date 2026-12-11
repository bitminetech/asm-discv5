import ImportedProofs.Discv5HashX86_64.Call

namespace Discv5.Hash.X86_64

open X86
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def testSelector : Instr := ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩
def branchKeccak : Instr := ⟨.jcc .ne 7, 2⟩

theorem dispatch_image (sha keccak : UInt32) :
    decode (image sha keccak) 58 = some (move .rdi .rsp) ∧
    decode (image sha keccak) 61 = some (move .rsi .rbx) ∧
    decode (image sha keccak) 64 = some testSelector ∧
    decode (image sha keccak) 67 = some branchKeccak := by
  unfold decode
  simp only [if_neg (by decide : ¬ 81 ≤ 58),if_neg (by decide : ¬ 81 ≤ 61),if_neg (by decide : ¬ 81 ≤ 64),if_neg (by decide : ¬ 81 ≤ 67)]
  simp only [if_neg (by decide : ¬ 58 < 56), if_neg (by decide : ¬ 61 < 56), if_neg (by decide : ¬ 64 < 56), if_neg (by decide : ¬ 67 < 56)]
  unfold decodePrefix
  simp only [image_before_calls sha keccak 58 (by decide),
    image_before_calls sha keccak 59 (by decide),
    image_before_calls sha keccak 60 (by decide),
    image_before_calls sha keccak 61 (by decide),
    image_before_calls sha keccak 62 (by decide),
    image_before_calls sha keccak 63 (by decide),
    image_before_calls sha keccak 64 (by decide),
    image_before_calls sha keccak 65 (by decide),
    image_before_calls sha keccak 66 (by decide),
    image_before_calls sha keccak 67 (by decide),
    image_before_calls sha keccak 68 (by decide),
    image_before_calls sha keccak 69 (by decide)]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem test_step (s : Cpu) (live : s.ms = none) :
    step testSelector s = {s with
      flags := Flags.logic .q (s.regs.get .rbp) s.oracle.draw.1 s.flags
      oracle := s.oracle.draw.2
      rip := s.rip + 3#64} := by
  simp [testSelector, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.trunc_q]

theorem branch_step (base : Val) (s : Cpu) (live : s.ms = none)
    (atBranch : s.rip = base + 67#64) (flag : s.flags.zf = (selector s == 0#64))
    (target : canonical (base + 76#64) = true) :
    step branchKeccak s = {s with rip := base + BitVec.ofNat 64 (callOffset s)} := by
  by_cases zero : selector s = 0#64 <;>
    simp [branchKeccak, step, Cpu.stopped, live, atBranch, Cc.eval, flag, zero,
      Cpu.setRip, Cpu.setRipChecked, BitVec.add_assoc, callOffset, target]

inductive DispatchTrace (base : Val) : Cpu → List Instr → Cpu → Prop where
  | nil (s : Cpu) : DispatchTrace base s [] s
  | cons {s out : Cpu} {i : Instr} {rest : List Instr} :
      fetch base s = some i → DispatchTrace base (step i s) rest out →
      DispatchTrace base s (i :: rest) out

private theorem move_step' (s : Cpu) (live : s.ms = none) (dst src : GPR) :
    step (move dst src) s = {s with
      regs := s.regs.set dst (s.regs.get src)
      rip := s.rip + 3#64} := by
  simp [move, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem fetched_dispatch (base : Val) (s : Cpu) (sha keccak : UInt32)
    (live : s.ms = none) (atDispatch : s.rip = base + 58#64)
    (loaded : imageLoaded base s.mem sha keccak)
    (canonicalBranch : canonical (base + 76#64) = true) :
    ∃ out, DispatchTrace base s [move .rdi .rsp, move .rsi .rbx, testSelector, branchKeccak] out ∧
      out.rip = base + BitVec.ofNat 64 (callOffset out) ∧ out.ms = none ∧ out.mem = s.mem ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rsp ∧
      out.regs.get .rsi = s.regs.get .rbx ∧ selector out = selector s ∧ out.flags.df = s.flags.df := by
  let s1 := step (move .rdi .rsp) s
  have e1 := move_step' s live .rdi .rsp
  have pc1 : s1.rip = base + 61#64 := by simp [s1, e1, atDispatch, BitVec.add_assoc]
  have live1 : s1.ms = none := (congrArg Cpu.ms e1).trans live
  let s2 := step (move .rsi .rbx) s1
  have e2 := move_step' s1 live1 .rsi .rbx
  have pc2 : s2.rip = base + 64#64 := by simp [s2, e2, pc1, BitVec.add_assoc]
  have live2 : s2.ms = none := (congrArg Cpu.ms e2).trans live1
  let s3 := step testSelector s2
  have e3 := test_step s2 live2
  have pc3 : s3.rip = base + 67#64 := by simp [s3, e3, pc2, BitVec.add_assoc]
  have live3 : s3.ms = none := (congrArg Cpu.ms e3).trans live2
  have flag : s3.flags.zf = (selector s3 == 0#64) := by
    simp [s3, e3, selector, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]
  have e4 := branch_step base s3 live3 pc3 flag canonicalBranch
  let out := step branchKeccak s3
  have f := dispatch_image sha keccak
  refine ⟨out, .cons ((fetched_at (by decide) (by decide) atDispatch loaded).trans f.1)
      (.cons ((fetched_at (by decide) (by decide) pc1 (by simpa [s1, e1] using loaded)).trans f.2.1)
      (.cons ((fetched_at (by decide) (by decide) pc2 (by simpa [s2, e2, s1, e1] using loaded)).trans f.2.2.1)
      (.cons ((fetched_at (by decide) (by decide) pc3 (by simpa [s3, e3, s2, e2, s1, e1] using loaded)).trans f.2.2.2)
      (.nil _)))), ?_⟩
  simp [out, e4, s3, e3, s2, e2, s1, e1, live, callOffset, selector, Flags.logic, Flags.fromResult,
    Regs.get_set_ne]

end Discv5.Hash.X86_64
