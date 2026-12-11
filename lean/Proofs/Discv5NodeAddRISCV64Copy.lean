import Proofs.Discv5NodeAddRISCV64CopySafety

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Discv5.Copy.RISCV64 in
theorem copy_trace {p : Discv5.Copy.RISCV64.Placement} {base : Address}
    {s t : Machine} {trace : List Discv5.Copy.RISCV64.Access}
    (entry : Discv5.Copy.RISCV64.Entry p base s) (run : Discv5.Copy.RISCV64.Call base s t trace) :
    trace = Discv5.Copy.RISCV64.publicTrace base (Discv5.Copy.RISCV64.output s).size
      (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s) := by
  have n : s.regs.get? .x12 = some (BitVec.ofNat 64 (output s).size) := by
    simpa [output] using entry.lengthRegister
  obtain ⟨path,_,returned,_,_,_⟩ := loop_fetched entry.ram (Discv5.Copy.RISCV64.Kept.refl s) (RAMFrame.refl _ _)
    entry.loaded entry.codeAligned entry.imageFit entry.atEntry entry.outputRegister entry.sourceRegister
    entry.linkRegister entry.linkAligned (output s).size (count s).isLt n
    (fun _ => offset_in_region entry.outputFit) (fun _ => offset_in_region entry.inputFit)
  have first : ∀ e ∈ publicTrace base (output s).size (pointer s) (sourcePointer s), e.pc ≠ link s := by
    intro event seen eq
    obtain ⟨index, bound, located⟩ := trace_pcs seen
    apply entry.returnOutside
    rw [← eq, located]
    exact offset_in_region entry.imageFit bound
  exact (Discv5.Copy.RISCV64.retires_first_unique run.retires path.forget
    run.returns returned run.first first).2

theorem copy_run {p : Placement} {s t : Machine} {base : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (ready : Discv5.Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) t)
    (ra : t.regs.get? .x1 = some (resumePC base offset))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (input : ∀ a, (Discv5.Copy.RISCV64.input t).Contains a → Readable p s a)
    (owns : ∀ a, (Discv5.Copy.RISCV64.output t).Contains a → Writable p s a) :
    ∃ (finish : Machine) (trace : List Discv5.Bucket.RISCV64.Access),
      Replay base (continuation s) t trace finish ∧ Frame p s finish ∧
      trace.length = 7 * (Discv5.Copy.RISCV64.output t).size + 2 ∧
      finish.regs.get? .PC = some (resumePC base offset) ∧ Discv5.Copy.RISCV64.Kept t finish ∧
      Discv5.Copy.RISCV64.inputBytes (copyPlacement p) finish (Discv5.Copy.RISCV64.output t).size
        (Discv5.Copy.RISCV64.pointer t) = Discv5.Copy.RISCV64.disclosed (copyPlacement p) t ∧
      (∀ physical, ¬Discv5.Copy.RISCV64.outputBacking (copyPlacement p) t physical →
        finish.mem[physical]? = t.mem[physical]?) ∧
      (SafeReplay p s base t trace finish ∧ PeerReplay p s base t trace finish) ∧
      trace = (Discv5.Copy.RISCV64.publicTrace (childPC base .copy) (Discv5.Copy.RISCV64.output t).size
        (Discv5.Copy.RISCV64.pointer t) (Discv5.Copy.RISCV64.sourcePointer t)).map copyAccess := by
  have verified := RISCV64.discv5_copy.equal
  obtain ⟨⟨finish, trace, done, length⟩, _, _⟩ :=
    verified.termination (copyPlacement p) (childPC base .copy) t ready
  obtain ⟨keep,_,ret⟩ := verified.abi _ _ _ _ _ ready done
  have result := (verified.reference _ _ _ _ _ ready done).1
  obtain ⟨_,_,_,outside,ram⟩ := verified.memorySafety _ _ _ _ _ ready done
  have link : Discv5.Copy.RISCV64.link t = resumePC base offset := by rw [Discv5.Copy.RISCV64.link,ra]; rfl
  rw [link] at ret
  have frameOut : Frame p s finish := by
    refine ⟨⟨frame.1.1.trans (copy_child_kept keep),frame.1.2.trans ram⟩,?_⟩
    intro physical denied
    apply (outside physical.toNat ?_).trans (frame.2 physical denied)
    rintro ⟨i, fit, same⟩
    have inside := offset_in_region ready.outputFit fit
    exact denied ⟨_,owns _ inside,(BitVec.eq_of_toNat_eq same).symm⟩
  exact ⟨finish,_,copy_replay entry done.retires,frameOut,by simpa using length,ret,keep,result,outside,
    copy_safety entry frame sp ready done input owns,by rw [copy_trace ready done]⟩

end Discv5.NodeAdd.RISCV64
