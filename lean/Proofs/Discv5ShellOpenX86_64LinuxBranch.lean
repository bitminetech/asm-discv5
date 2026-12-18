import Proofs.Discv5ShellOpenX86_64LinuxTag

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Operation → Val} {i : Slot} {n : Nat} {log : List Receipt}

def compared (t : Cpu) (x y : Val) (len : Nat) : Cpu :=
  (t.setFlags (Flags.sub .q x y t.flags)).setRip (t.rip + BitVec.ofNat 64 len)

theorem comparedZero (t : Cpu) (x y : Val) (len : Nat) :
    (compared t x y len).flags.zf = decide (x = y) := by
  change (Value.trunc .q (Value.trunc .q (x - y)) == 0#64) = _
  simp only [Value.trunc, show Size.q.mask = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  change (x - y : BitVec 64) = 0#64 ↔ x = y
  constructor
  · intro h
    have eq := congrArg (· + y) h
    simpa [BitVec.sub_add_cancel] using eq
  · rintro rfl; exact BitVec.sub_self _

theorem comparedError (t : Cpu) (x : Val) (len : Nat) :
    Cc.ae.eval (compared t x (-4095) len).flags = decide (-4095#64 ≤ x) := by
  change (!decide (Value.uval .q x < Value.uval .q (-4095#64))) = _
  simp only [Value.uval, Value.trunc, show Size.q.mask = BitVec.allOnes 64 from rfl,
    BitVec.and_allOnes, ← BitVec.lt_def]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.not_lt]

theorem Path.compare (p : Path ep s c flags t v i n log) (e : Entry g ep s)
    (j : Slot) (y : Val) (len : Nat)
    (meaning : instruction i = .user ⟨.bin .cmp .q (.reg .rax) (.imm y), len⟩)
    (offset : offsets[i.val]! + len = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = len := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    Path ep s c flags (compared t t.regs.rax y len) v j (n + 1) log := by
  refine p.plain e j _ meaning ?_ p.work.live rfl rfl rfl rfl rfl
    (p.stride j len offset) (by rw [width]; rfl) rd wr user succ
  simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get, compared, Value.trunc, Size.mask]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes, BitVec.and_allOnes]

theorem Path.branch (p : Path ep s c flags t v i n log) (e : Entry g ep s)
    (j : Slot) (cc : Cc) (dist len : Nat) (taken : Bool)
    (meaning : instruction i = .user ⟨.jcc cc (BitVec.ofNat 64 dist), len⟩)
    (test : cc.eval t.flags = taken)
    (succ : next (layout ep s) c.replies i.val = j.val)
    (offset : offsets[i.val]! + len + (if taken then dist else 0) = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = len := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl) :
    Path ep s c flags (t.setRip (pcAt s.rip j)) v j (n + 1) log := by
  refine p.plain e j _ meaning ?_ p.work.live rfl rfl rfl rfl rfl rfl
    (by rw [width]; rfl) rd wr user succ
  have canonicalDest := (e.codeGrant _ (.inl (inText e.codeValid j))).2
  have target : t.rip + BitVec.ofNat 64 len + BitVec.ofNat 64 (if taken then dist else 0) =
      pcAt s.rip j := by
    rw [p.pc, pcAt, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc, offset]
    rfl
  cases taken
  · simp only [Bool.false_eq_true, if_false, BitVec.add_zero] at target
    simp [step, Cpu.stopped, p.work.live, test, target]
  · simp only [if_true] at target
    simp [step, Cpu.stopped, p.work.live, test, target, Cpu.setRipChecked, canonicalDest, Cpu.setRip]

end Discv5.ShellOpen.X86_64.Linux
