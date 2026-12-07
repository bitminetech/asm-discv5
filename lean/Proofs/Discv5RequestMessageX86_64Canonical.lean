import Proofs.Discv5RequestMessageX86_64Access
import Proofs.Discv5RLPUIntX86_64Replay
import Proofs.Discv5RLPHeaderX86_64Replay

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 14000

private theorem offset_inside {r : Region} {p : Address} (valid : r.Valid)
    (inside : (p - r.base).toNat < r.size) : r.Contains p := by
  have hit := offset_in valid inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hit
  exact hit

private theorem uint_trace_pcs {base : Address} {a b : Cpu} {trace : List RLPUInt.X86_64.Access}
    (replay : RLPUInt.X86_64.Retires base a trace b) (valid : (Region.mk base 86).Valid) :
    ∀ e ∈ trace, (Region.mk base 86).Contains e.ip := by
  induction replay with
  | done => simp
  | @next start _ _ events i _ fetched _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | tail
    · have pc : (RLPUInt.X86_64.observe i start).ip = start.rip := by
        unfold RLPUInt.X86_64.observe
        split <;> rfl
      rw [pc]
      apply offset_inside valid
      change (start.rip - base).toNat < 86
      by_cases small : (start.rip - base).toNat < 86
      · exact small
      · unfold RLPUInt.X86_64.fetch at fetched
        have empty : (RLPUInt.X86_64.memoryImage base start.mem).drop (start.rip - base).toNat = [] :=
          List.drop_eq_nil_of_le (by simpa [RLPUInt.X86_64.memoryImage] using Nat.le_of_not_gt small)
        rw [empty] at fetched
        contradiction
    · exact ih e tail

private theorem header_trace_pcs {base : Address} {a b : Cpu} {trace : List RLPHeader.X86_64.Access}
    (replay : RLPHeader.X86_64.Retires base a trace b) (valid : (Region.mk base 70).Valid) :
    ∀ e ∈ trace, (Region.mk base 70).Contains e.ip := by
  induction replay with
  | done => simp
  | @next start _ _ events i _ fetched _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | tail
    · have pc : (RLPHeader.X86_64.observe i start).ip = start.rip := by
        unfold RLPHeader.X86_64.observe
        split <;> rfl
      rw [pc]
      apply offset_inside valid
      change (start.rip - base).toNat < 70
      by_cases small : (start.rip - base).toNat < 70
      · exact small
      · unfold RLPHeader.X86_64.fetch at fetched
        have empty : (RLPHeader.X86_64.memoryImage base start.mem).drop (start.rip - base).toNat = [] :=
          List.drop_eq_nil_of_le (by simpa [RLPHeader.X86_64.memoryImage] using Nat.le_of_not_gt small)
        rw [empty] at fetched
        contradiction
    · exact ih e tail

theorem uint_canonical (checked : CheckedUInt) {g : RLPUInt.X86_64.Authority} {s t : Cpu}
    {trace : List RLPUInt.X86_64.Access} (entry : RLPUInt.X86_64.Entry g s)
    (done : RLPUInt.X86_64.Completed s t trace) : trace = RLPUInt.X86_64.callTrace s := by
  have apart : RLPUInt.X86_64.Separation s.rip s.regs.rsp s.regs.rdi (RLPUInt.X86_64.result s).length := by
    refine ⟨?_, ?_⟩
    · intro i hi j hj eq
      exact entry.codeSeparate _ (offset_in entry.codeExtent hj) (eq ▸ offset_in entry.outputExtent hi)
    · intro i hi j hj eq
      exact entry.stackSeparate _ (offset_in entry.stackExtent hj) (eq ▸ offset_in entry.outputExtent hi)
  obtain ⟨other, native, endPC, _, _⟩ := RLPUInt.X86_64.replay entry.loaded entry.live entry.nonzeroTarget
    entry.longTarget entry.loopTarget entry.returnTarget apart
  have exactRun : RLPUInt.X86_64.Completed s other (RLPUInt.X86_64.callTrace s) :=
    ⟨native, endPC, fun e seen eq => entry.returnOutside (eq ▸ uint_trace_pcs native entry.codeExtent e seen)⟩
  exact checked.publicTrace g g s s t other trace _ entry entry ⟨rfl, rfl, rfl, rfl, rfl⟩ done exactRun

theorem header_canonical (checked : MsgFinish.X86_64.CheckedHeader) {g : Authority} {s t : Cpu}
    {trace : List RLPHeader.X86_64.Access} (entry : RLPHeader.X86_64.Entry g s)
    (done : RLPHeader.X86_64.Completed s t trace) : trace = RLPHeader.X86_64.callTrace s := by
  have apart : RLPHeader.X86_64.Separation s.rip s.regs.rsp s.regs.rdi (RLPHeader.X86_64.result s).length := by
    refine ⟨?_, ?_⟩
    · intro i hi j hj eq
      exact entry.codeSeparate _ (offset_in entry.codeExtent hj) (eq ▸ offset_in entry.outputExtent hi)
    · intro i hi j hj eq
      exact entry.stackSeparate _ (offset_in entry.stackExtent hj) (eq ▸ offset_in entry.outputExtent hi)
  obtain ⟨other, native, endPC, _, _⟩ := RLPHeader.X86_64.replay entry.loaded entry.live entry.longTarget
    entry.loopTarget entry.returnTarget apart
  have exactRun : RLPHeader.X86_64.Completed s other (RLPHeader.X86_64.callTrace s) :=
    ⟨native, endPC, fun e seen eq => entry.returnOutside (eq ▸ header_trace_pcs native entry.codeExtent e seen)⟩
  exact checked.publicTrace g g s s t other trace _ entry entry ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ done exactRun

end Discv5.RequestMessage.X86_64
