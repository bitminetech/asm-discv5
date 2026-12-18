import Proofs.Discv5ShellOpenX86_64LinuxTrap

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Operation → Val} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {resources : ResourceState}

def Complete (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Operation → Val)
    (out : Output) (log : List Receipt) : Prop :=
  ∃ t, Path ep s c flags t (resultView ep out) 81 156 log

def Done (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Operation → Val) : Prop :=
  Complete ep s c flags (reference .linux ep c.replies).output (nativeTrace amd64 (scratch s) ep c)

theorem report (e : Entry g ep s) (p : Path ep s c flags t (initialized ep) 80 n log)
    (err : Val) (value : t.regs.r14 = err) (fit : n + 1 ≤ 156) :
    Complete ep s c flags (failure err).output log := by
  have done := p.storeCell e 81 .error .r12 16 (.reg .r14) 5 err rfl rfl rfl
    (by change t.regs.r14 &&& BitVec.allOnes 64 = _; rw [BitVec.and_allOnes, value])
    (congrArg (· + _) p.work.event) rfl rfl rfl rfl rfl rfl
  have same : putCell (initialized ep) .error err = resultView ep (failure err).output := by
    funext i
    cases i <;> rfl
  rw [same] at done
  exact ⟨_, done.weaken fit⟩

def negated (t : Cpu) : Cpu :=
  ((t.setFlags (Flags.neg .q t.regs.r14 t.flags)).setReg .q .r14 (-t.regs.r14)).setRip (t.rip + 3)

theorem negateError (p : Path ep s c flags t v i n log) (e : Entry g ep s) (j : Slot)
    (meaning : instruction i = .user ⟨.un .neg .q (.reg .r14), 3⟩ := by rfl)
    (offset : offsets[i.val]! + 3 = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = 3 := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    Path ep s c flags (negated t) v j (n + 1) log := by
  refine p.plain e j _ meaning ?_ p.work.live rfl rfl rfl rfl rfl
    (p.stride j 3 offset) (by rw [width]; rfl) rd wr user succ
  simp [step, Cpu.stopped, p.work.live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Regs.get, negated, Flags.subResult, Value.trunc, Size.mask]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes,
    BitVec.and_allOnes]

theorem Path.jump (p : Path ep s c flags t v i n log) (e : Entry g ep s) (j : Slot) (d : Nat)
    (meaning : instruction i = .user ⟨.jmp (.rel (BitVec.ofNat 64 d)), 2⟩ := by rfl)
    (offset : offsets[i.val]! + (2 + d) = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = 2 := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    Path ep s c flags (t.setRip (pcAt s.rip j)) v j (n + 1) log := by
  refine p.plain e j _ meaning ?_ p.work.live rfl rfl rfl rfl rfl rfl
    (by rw [width]; rfl) rd wr user succ
  have dest := (e.codeGrant _ (.inl (inText e.codeValid j))).2
  have edge : t.rip + 2#64 + BitVec.ofNat 64 d = pcAt s.rip j := by
    rw [BitVec.add_assoc]
    have h := p.stride j (2+d) offset
    rw [BitVec.ofNat_add] at h
    exact h
  simp [step, Cpu.stopped, p.work.live, edge, Cpu.setRipChecked, dest, Cpu.setRip]

theorem cleanup (e : Entry g ep s) (p72 : Path ep s c flags t (initialized ep) 72 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd)
    (err : Val) (raw : t.regs.rax = -err) (fit : n + 7 ≤ 156) :
    Complete ep s c flags (failure err).output (log ++ [record s ep c .close]) := by
  have p73 := p72.move e 73 (.mov .q (.reg .r14) (.reg .rax)) 3 .r14 _ rfl
    (moveRegister _ p72.work.live _ _ _)
  have p74 := negateError p73 e 74
  have p75 := p74.move e 75 (.mov .q (.reg .rdi) (.reg .r13)) 3 .rdi _ rfl
    (moveRegister _ p74.work.live _ _ _)
  have p76 := p75.move e 76 (.mov .d (.reg .rax) (.imm 3)) 5 .rax 3 rfl
    (moveImmediate _ p75.work.live _ _ _ rfl)
  have p77 := p76.trap e .close 77 (by
    change Call.close 3 t.regs.r13 = _
    rw [fd]; rfl)
  have p80 := p77.jump e 80 6
  apply report e p80 err _ fit
  change -t.regs.rax = _
  rw [raw, BitVec.neg_neg]

end Discv5.ShellOpen.X86_64.Linux
