import Proofs.Discv5ShellReceiveMacOSX86BlockAccess
import Proofs.Discv5ShellReceiveMacOSX86WholePrefix

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.Bucket.X86_64 (spillAddress spill_one_less)
open Discv5.ShellReceive.X86_64.Linux (pushInstruction)

theorem Segment.fetch_sites (h : Segment base stop s xs t) :
    ∀ o ∈ xs, ∃ i : Slot, o.pc = pcAt base i ∧ o.width = (instruction i).len := by
  induction h with
  | done => simp
  | ordinary i _ _ pc _ _ _ ih =>
    intro o mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨i, (observe_geometry _ _).1.trans pc, (observe_geometry _ _).2⟩
    · exact ih o tail

def EntryAccess (s : Cpu) (o : Access) : Prop :=
  o.read = none ∧ (o.write = none ∨ o.write = some (s.regs.rsp - 272, 8) ∨
    ∃ i : Fin 6, o.write = some (spillAddress s (i.val+1), 8))

theorem save_access (live : s.ms = none) (i : Fin firstBlock.length) :
    EntryAccess s (observe (prefixState s firstBlock i.val) firstBlock[i.val]) := by
  rcases i with ⟨n,h⟩
  change n < 10 at h
  by_cases early : n < 6
  · have known : ∀ i : Fin 6, firstBlock[i.val]'(Nat.lt_trans i.isLt (by decide : 6 < firstBlock.length)) =
        pushInstruction i.val := by decide +kernel
    rw [first_push_prefix s live n (by omega), known ⟨n,early⟩]
    refine ⟨rfl, .inr (.inr ⟨⟨n,early⟩, ?_⟩)⟩
    change some (spillAddress s n - 8#64, 8) = some (spillAddress s (n+1), 8)
    rw [spill_one_less]
  have late : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases late with rfl | rfl | rfl | rfl <;> exact ⟨rfl, .inl rfl⟩

namespace Timer
variable {tr : Trace}

theorem Execution.entry_access (r : Execution s exports api c tr actions t)
    (e : EntryLoans s exports) : ∀ o ∈ tr.entry, EntryAccess s o := by
  obtain ⟨_,front,_⟩ := r
  obtain ⟨xs,_,run,ok⟩ := (prologue_block e.image e.live).accesses e.outside
    (EntryAccess s) (save_access e.live) firstBlock.length (Nat.le_refl _)
  rw [prefixState, List.take_length, prologue_exec _ e.live] at run
  have pc : (prologue s).rip = pcAt s.rip LocalCall.now.slot := rfl
  have image := e.image.stable.image
  rw [← prologue_memory] at image
  have call := actual_step (s := prologue s) e.live (pc ▸ e.outside _) image _ pc
  have last := clock_external e
  rw [(LinkedRun.unique front.block (run.append call).block last last).1]
  intro o mem
  rcases List.mem_append.mp mem with m | m
  · exact ok o m
  · rw [List.mem_singleton] at m
    rw [m, (local_call_encoded .now).1]
    refine ⟨rfl, .inr (.inl ?_)⟩
    change some ((prologue s).regs.rsp - 8#64, 8) = some (s.regs.rsp - 272, 8)
    exact congrArg (fun p : Val => some (p, 8)) (named_clock_frame s)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
