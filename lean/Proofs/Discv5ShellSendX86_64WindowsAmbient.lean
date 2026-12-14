import Proofs.Discv5ShellSendX86_64WindowsContract
import Proofs.Discv5ShellSendX86_64LinuxAmbient

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def Ambient (s t : Cpu) : Prop :=
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
    t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

theorem Ambient.refl (s : Cpu) : Ambient s s := ⟨rfl, rfl, rfl, rfl⟩

theorem Ambient.trans {s t u : Cpu} (a : Ambient s t) (b : Ambient t u) : Ambient s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

def sharedSite (i : WrapperSite) : Linux.Site :=
  ⟨if i.val < 35 then i.val else i.val + 1, by
    have bound := i.isLt
    change i.val < 45 at bound
    change (if i.val < 35 then i.val else i.val + 1) < 46
    split <;> omega⟩

def distinctInstructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 184), 7⟩,
    ⟨.mov .d (.reg .r13) (.imm 10022), 6⟩, ⟨.jcc .ne 76, 2⟩,
    ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩, ⟨.call (.rel (-0x3f3)), 5⟩,
    ⟨.mov .d (.reg .r13) (.imm 10047), 6⟩, ⟨.jcc .e 47, 2⟩,
    ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩,
    ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩,
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩,
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩,
    ⟨.lea .q .rdx {base := some .rbp, disp := 56}, 4⟩,
    ⟨.mov .d (.reg .r8) (.mem {base := some .rbp, disp := 48}), 4⟩,
    ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩, ⟨.call (.rel 0xd60), 5⟩,
    ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩, ⟨.jcc .ne 13, 2⟩,
    ⟨.call (.rel 0xd26), 5⟩, ⟨.mov .d (.reg .r13) (.reg .rax), 3⟩,
    ⟨.bin .add .q (.reg .rsp) (.imm 184), 7⟩]

def readsIndirectTarget (instr : Instr) : Bool :=
  match instr.op with
  | .call (.indirect (.mem _)) | .jmp (.indirect (.mem _)) => true
  | _ => false

theorem instruction_cases :
    ∀ i : WrapperSite, (decode (bytesAt (sharedSite i)) = some (.user (siteInstr i)) ∧
      readsIndirectTarget (siteInstr i) = false) ∨
      (distinctInstructions.any fun op => decide (siteInstr i = op)) = true := by
  decide +kernel

private theorem Ambient.ofLinux {s t : Cpu} (h : Linux.Ambient s t) : Ambient s t :=
  ⟨h.1, h.2.1, h.2.2.1, congrArg (fun x : BitVec 32 => x &&& 0xffffffc0#32) h.2.2.2.2.1⟩

theorem user_ambient (i : WrapperSite) (s : Cpu)
    (code : siteInstr i = instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  subst instr
  rcases instruction_cases i with ⟨same, _⟩ | other
  · exact .ofLinux (Linux.user_ambient (sharedSite i) _ s same live)
  · obtain ⟨op, member, sameInstruction⟩ := List.any_eq_true.mp other
    have same : siteInstr i = op := of_decide_eq_true sameInstruction
    rw [same]
    have cases := member
    simp only [distinctInstructions, List.mem_cons, List.not_mem_nil, or_false] at cases
    rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] <;>
      simp [Ambient, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
        Cpu.push, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
        Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView, Value.trunc,
        Size.mask, Ea.addr, Ea.offset, Flags.logic, Flags.fromResult, Cpu.setRipChecked, Cpu.halt,
        Flags.sub, Flags.add]
      <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult]) | rfl)

theorem ambient_of_child {s t : Cpu} {base stop events}
    (run : Discv5.ShellSockaddr.X86_64.Completed .windows base stop s events t) : Ambient s t := by
  induction run with
  | returned => exact .refl _
  | @next s final instr tail live away fetched suffix ih =>
    unfold Discv5.ShellSockaddr.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · have step := Linux.child_instruction_ambient s live instr _ fetched
      exact (show Ambient s (X86.step instr s) from
        ⟨step.1, step.2.1, step.2.2.1, congrArg (fun x : BitVec 32 => x &&& 0xffffffc0#32) step.2.2.2.2.1⟩).trans ih
    · cases fetched

theorem native_ambient (v : Volatile) (s : Cpu) : Ambient s (v.finish s) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change (((s.mxcsr &&& 0xffffffc0#32) ||| (v.mxcsr &&& 0x3f#32)) &&& 0xffffffc0#32) = _
  simp [BitVec.and_or_distrib_right, BitVec.and_assoc]

theorem thunk_ambient (name : Import) (s : Cpu) (live : s.ms = none) :
    Ambient s (step (thunkInstr name) s) := by
  simp [thunkInstr, Ambient, step, Cpu.stopped, live, Cpu.setRipChecked, Cpu.halt, Cpu.setRip]
  all_goals split <;> simp [Cpu.halt, Cpu.setRip]

theorem Edge.ambient {api g table socket base stop p s trace effects q t}
    (run : Edge api g table socket base stop p s trace effects q t) : Ambient s t := by
  cases run with
  | instruction site live _ _ _ exec =>
    cases site with
    | wrapper i => exact exec ▸ user_ambient i s rfl live
    | thunk name => exact exec ▸ thunk_ambient name s live
  | child _ _ reached => exact ambient_of_child reached
  | @send s t c _ native =>
    rw [native.2.2.2.2.2]
    exact native_ambient api.sendVolatile s
  | error _ native =>
    rw [native.2.2.2]
    exact native_ambient api.errorVolatile s

theorem Replay.ambient {api g table socket base stop p s trace effects q t}
    (run : Replay api g table socket base stop p s trace effects q t) : Ambient s t := by
  induction run with
  | empty => exact .refl _
  | extend edge _ ih => exact edge.ambient.trans ih

end Discv5.ShellSend.X86_64.Windows
