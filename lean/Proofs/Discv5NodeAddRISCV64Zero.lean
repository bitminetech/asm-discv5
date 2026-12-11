import Proofs.Discv5NodeAddRISCV64ZeroSafety

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Discv5.Zero.RISCV64 in
theorem zero_trace {p : Discv5.StoreBE.RISCV64.Placement} {ordinary : Address → Prop}
    {base : Address} {s t : Machine} {trace : List Discv5.Zero.RISCV64.Access}
    (entry : Discv5.Zero.RISCV64.Entry p ordinary base s)
    (run : Discv5.Zero.RISCV64.Completed base s t trace) :
    trace = Discv5.Zero.RISCV64.publicTrace base (Discv5.StoreBE.RISCV64.pointer s)
      (Discv5.Zero.RISCV64.count s).toNat := by
  have frame : LoadedFrame p ordinary base s s := ⟨.refl s, .refl ordinary s, entry.loaded⟩
  have span : Span (output s) (Discv5.StoreBE.RISCV64.pointer s) (count s).toNat :=
    fun i fit => offset_in_region entry.outputValid fit
  have n : s.regs.get? .x11 = some (BitVec.ofNat 64 (count s).toNat) := by simpa using entry.len
  obtain ⟨u,path,_,_,_,returned,_,_⟩ :=
    fill_call entry frame (Discv5.StoreBE.RISCV64.pointer s) (count s).toNat (count s).isLt entry.starts entry.ptr n span
  exact (run.1.unique path.erase run.2 returned).2

theorem zero_run {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (ready : Discv5.Zero.RISCV64.Entry (zeroPlacement p) p.ordinary (childPC base .zero) t)
    (ra : t.regs.get? .x1 = some (resumePC base 204))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (owns : ∀ a, (Discv5.Zero.RISCV64.output t).Contains a → Writable p s a) :
    ∃ (finish : Machine) (trace : List Discv5.Bucket.RISCV64.Access),
      Replay base (continuation s) t trace finish ∧ Frame p s finish ∧
      trace.length = 5 * (Discv5.Zero.RISCV64.count t).toNat + 2 ∧
      finish.regs.get? .PC = some (resumePC base 204) ∧ Discv5.Zero.RISCV64.Kept t finish ∧
      (∀ a, (Discv5.Zero.RISCV64.output t).Contains a → (view p finish).byteAt a = 0#8) ∧
      (∀ physical, ¬Discv5.Zero.RISCV64.Backing (zeroPlacement p) t physical →
        finish.mem[physical]? = t.mem[physical]?) ∧
      (SafeReplay p s base t trace finish ∧ PeerReplay p s base t trace finish) ∧
      trace = (Discv5.Zero.RISCV64.publicTrace (childPC base .zero) (Discv5.StoreBE.RISCV64.pointer t)
        (Discv5.Zero.RISCV64.count t).toNat).map zeroAccess := by
  have verified := RISCV64.discv5_zero.equal
  obtain ⟨finish, trace, done, length, _⟩ :=
    verified.termination (zeroPlacement p) p.ordinary (childPC base .zero) t ready
  obtain ⟨keep, ret⟩ := verified.abi _ _ _ _ _ _ ready done
  have result := (verified.reference _ _ _ _ _ _ ready done).2
  obtain ⟨_,ram,outside⟩ := verified.memorySafety _ _ _ _ _ _ ready done
  have link : Discv5.StoreBE.RISCV64.link t = resumePC base 204 := by
    simp [Discv5.StoreBE.RISCV64.link,ra]
  rw [link] at ret
  have actual := done.1
  rw [link] at actual
  have frameOut : Frame p s finish := by
    refine ⟨⟨frame.1.1.trans (zero_child_kept keep),frame.1.2.trans ram⟩,?_⟩
    intro physical denied
    apply (outside physical.toNat ?_).trans (frame.2 physical denied)
    rintro ⟨i, fit, same⟩
    have inside := offset_in_region ready.outputValid fit
    exact denied ⟨_,owns _ inside,(BitVec.eq_of_toNat_eq same).symm⟩
  refine ⟨finish,_,zero_replay entry actual,frameOut,by simpa using length,ret,keep,?_,outside,zero_safety entry frame sp ready ra done owns,?_⟩
  · intro addr within
    have zero := result addr within
    unfold Discv5.Zero.reference at zero
    rw [if_pos (show (Discv5.StoreBE.RISCV64.pointer t).toNat ≤ addr.toNat ∧ addr.toNat < (Discv5.StoreBE.RISCV64.pointer t).toNat + (Discv5.Zero.RISCV64.count t).toNat from within)] at zero
    exact zero
  · rw [zero_trace ready done]

end Discv5.NodeAdd.RISCV64
