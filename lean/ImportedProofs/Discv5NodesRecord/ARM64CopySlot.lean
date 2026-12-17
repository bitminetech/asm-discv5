import ImportedProofs.Discv5NodesRecord.ARM64CommonRun
import ImportedProofs.Discv5OnAddNode.ARM64DecoderRegs

namespace Discv5.NodesRecord.ARM64
open Crypto.ARM64.Imported Crypto.ARM64.Linked
open Arm64 Discv5.Copy.ARM64 Discv5.ENRDecode.ARM64
open Discv5.ENRDecode.ARM64.Architectural (clean registers)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

private theorem copy_step {op : Instr} (ok : op ∈ instructions) : scalarOpcode op = true := by
  simp only [instructions,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem copy_exec {op : Instr} (base : Addr) (s : State) (ok : op ∈ instructions) :
    (Copy.ARM64.program base).evalInst op s = replayExec op s := by
  simp only [instructions,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem replay_clean {base stop : Addr} {s u : State} {xs}
    (run : Copy.ARM64.Replay base stop s xs u)
    (ok : ∀ e ∈ xs, e.instruction ∈ instructions) :
    ∃ ys, Copy.ARM64.Replay base stop (clean s) ys (clean u) := by
  induction run with
  | done => exact ⟨_,.done _⟩
  | @next s u op trace live before fetch _ ih =>
    obtain ⟨ys,next⟩ := ih (fun e h => ok e (List.mem_cons_of_mem _ h))
    have id : (Copy.ARM64.observe s op).instruction = op := by
      unfold Copy.ARM64.observe
      split <;> rfl
    have valid := ok _ List.mem_cons_self
    rw [id] at valid
    refine ⟨_, .next (s := clean s) (i := op) (trace := ys) live before fetch ?_⟩
    have step : (Copy.ARM64.program base).evalInst op (clean s) = clean ((Copy.ARM64.program base).evalInst op s) :=
      by rw [copy_exec _ _ valid,copy_exec _ _ valid,Architectural.step op (copy_step valid)]
    rw [step]
    exact next

theorem clean_copy {s u : State} {xs} (entry : Copy.ARM64.Entry s) (run : Completed s u xs) :
    ∃ ys, Copy.ARM64.Replay s.pc (continuation s) (clean s) ys (clean u) := by
  have effects := ARM64.discv5_copy.equal.effects
  simp only [Copy.ARM64.requirements] at effects
  exact replay_clean run.1 (effects _ _ _ entry run).2

theorem clean_cursor {base stop : Addr} {s : State} {n} (c : Copy.ARM64.Cursor base stop s n) :
    Copy.ARM64.Cursor base stop (clean s) n :=
  ⟨⟨c.live.image,c.live.running,c.live.returnSeparate⟩,c.count,c.writable,c.readable,
    c.codeSeparate,c.buffersSeparate⟩

end Discv5.NodesRecord.ARM64
