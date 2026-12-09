import Proofs.Discv5CandidateInsertX86_64EqualLift

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)
set_option maxRecDepth 4096

theorem runEqual {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : EqualCall initial s) :
    let entered := enteredEqual initial s
    ∃ t trace, NativeTrace initial.rip (continuation initial) s
        (⟨sitePC initial.rip 14, 5, none, some (spillAddress initial 8, 8)⟩ :: trace) t ∧
      t.rip = equalResume initial.rip ∧ t.mem = entered.mem ∧ t.ms = none ∧
      t.regs.rsp = spillAddress initial 7 ∧
      t.regs.rax = Discv5.Reference.byteEqual
        (fun i => entered.mem.read (entered.regs.rdi + BitVec.ofNat 64 i))
        (fun i => entered.mem.read (entered.regs.rsi + BitVec.ofNat 64 i)) entered.regs.rdx.toNat ∧
      t.regs.rbx = entered.regs.rbx ∧ t.regs.rbp = entered.regs.rbp ∧
      t.regs.r12 = entered.regs.r12 ∧ t.regs.r13 = entered.regs.r13 ∧
      t.regs.r14 = entered.regs.r14 ∧ t.regs.r15 = entered.regs.r15 := by
  obtain ⟨first, frame, stack, link⟩ := enter_equal entry ready
  let entered := enteredEqual initial s
  have loaded : Discv5.Model.ByteEqual.X86_64.ImageLoaded entered.rip entered.mem := frame.outside.equalImage entry
  have live : entered.ms = none := ready.cursor.live
  have region : (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have valid := entry.codeValid _ region
  have loopCanonical : canonical (entered.rip + 5#64) = true := by
    have within := offset_in valid (i := 5) (by decide : 5 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length)
    exact (entry.executable _ region _ within).2
  have exitCanonical : canonical (entered.rip + 29#64) = true := by
    have within := offset_in valid (i := 29) (by decide : 29 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length)
    exact (entry.executable _ region _ within).2
  have resumeCanonical : canonical (equalResume initial.rip) = true := site_canonical entry 15
  have returnCanonical : canonical (entered.mem.readSize .q entered.regs.rsp) = true := by rw [stack, link]; exact resumeCanonical
  obtain ⟨run, _, result, returned, popped, memory, running, rbx, rbp, r12, r13, r14, r15⟩ :=
    Discv5.Model.ByteEqual.X86_64.replay_returns entered loaded live loopCanonical exitCanonical returnCanonical
  let t := Discv5.Model.ByteEqual.X86_64.executeCall entered
  let trace := blend (equalPC initial.rip) (Discv5.Model.ByteEqual.X86_64.callSites entered.regs.rdx.toNat)
      (Discv5.Model.ByteEqual.X86_64.dataReads entered (Discv5.Model.ByteEqual.X86_64.callSites entered.regs.rdx.toNat))
  have tail : NativeTrace initial.rip (continuation initial) entered trace t := inlineEqual entry run
  have resume : t.rip = equalResume initial.rip := by rw [returned, stack, link]
  have sp : t.regs.rsp = spillAddress initial 7 := by
    rw [popped, stack, ← Discv5.Bucket.X86_64.spill_one_less]
    exact BitVec.sub_add_cancel _ _
  exact ⟨t, trace, (NativeTrace.ofReplay first).append tail, resume, memory, running, sp,
    result, rbx, rbp, r12, r13, r14, r15⟩

end Discv5.CandidateInsert.X86_64
