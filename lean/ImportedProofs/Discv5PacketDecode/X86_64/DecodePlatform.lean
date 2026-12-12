import ImportedProofs.Discv5PacketDecode.X86_64.DecodeAccess

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event platformState)

theorem Schedule.platform {base : Val} {edges : CallWords} {a : Authority}
    {scope : BorrowScope} {peer : Environment scope} {tick : Nat} {s out : Cpu}
    {events : List Event} (run : Schedule base edges a peer tick s events out) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (form.platform _ live)

private theorem copyPlatform {s : Cpu} {op : Instr} (live : s.ms = none)
    (known : op ∈ Discv5.Copy.X86_64.instructions) : platformState (step op s) = platformState s := by
  open Discv5.Copy.X86_64 in
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at known
  open Discv5.Copy.X86_64 CopySchedule in
  rcases known with rfl | rfl | rfl | rfl
  · rw [Discv5.Copy.X86_64.loadCounter, step_mov_reg_reg .q .rcx .rdx live]
    rfl
  · by_cases empty : s.regs.rcx = 0
    · rw [Discv5.Copy.X86_64.iterationExit _ live empty]
      rfl
    · rw [CopySchedule.copy_iteration _ live empty]
      rfl
  · rw [Discv5.Copy.X86_64.setResult, step_mov_reg_reg .q .rax .rdi live]
    rfl
  · by_cases canon : canonical (s.mem.readSize .q s.regs.rsp) = true
    · rw [Discv5.Copy.X86_64.ret, step_ret_taken live canon]
      rfl
    · have denied : canonical (s.mem.readSize .q s.regs.rsp) = false := by simpa using canon
      simp [Discv5.Copy.X86_64.ret, step, Cpu.stopped, live, Cpu.readMem, Regs.get, denied, Cpu.halt, platformState]

theorem CopySchedule.Scheduled.platform {base stop : Val} {scope : BorrowScope}
    {peer : Environment scope} {tick : Nat} {s out : Cpu}
    {events : List Discv5.Copy.X86_64.Observation}
    (run : CopySchedule.Scheduled base stop peer tick s events out) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | @next tick s out op rest live _ fetched _ _ _ _ ih =>
    have known : op ∈ Discv5.Copy.X86_64.instructions := by
      dsimp only [Discv5.Copy.X86_64.fetch] at fetched
      split at fetched
      · exact Discv5.Copy.X86_64.decode_member fetched
      · contradiction
    exact ih.trans (copyPlatform live known)

private theorem loadBEPlatform {s : Cpu} {op : Instr} (live : s.ms = none)
    (known : op ∈ Discv5.LoadBE.X86_64.instructions) : platformState (step op s) = platformState s := by
  open Discv5.LoadBE.X86_64 in
  simp only [Discv5.LoadBE.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at known
  open Discv5.LoadBE.X86_64 in
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [clear, test, branch, shiftByte, loadByte, combine, advancePointer, decreaseCount, again, ret,
      step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.undefBit, Cpu.halt, platformState,
      wellFormed2, Operand.isMem, Value.writeView]
  all_goals (repeat' first | rfl | split) <;> try (simp; done)
  unfold Flags.shiftFlags
  simp [Flags.fromResult]

theorem LoadBESchedule.Scheduled.platform {base : Val} {scope : BorrowScope}
    {peer : Environment scope} {tick : Nat} {s out : Cpu}
    {events : List Discv5.LoadBE.X86_64.Access}
    (run : LoadBESchedule.Scheduled base peer tick s events out) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | next live _ known _ _ _ _ ih => exact ih.trans (loadBEPlatform live known)

theorem NativeSchedule.platform {p : Program} {a : Authority} {scope : BorrowScope}
    {peer : Environment scope} {tick : Nat} {s out : Cpu} {events : List NativeEvent}
    (run : NativeSchedule p a peer tick s events out) :
    platformState out = platformState s := by
  induction run with
  | finish => rfl
  | scalar localRun _ ih | copy localRun _ ih | loadBE localRun _ ih =>
    exact ih.trans localRun.platform
  | ctr call _ cpu _ _ _ ran _ _ ih =>
    exact ih.trans ((ctr_keeps_platform ran).trans (congrArg platformState cpu))

end Discv5.PacketDecode.X86_64
