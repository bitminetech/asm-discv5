import Proofs.Discv5SessionPutX86_64FindWindow
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySimpa false

theorem Replay.prefix_put {base stop : Address} {s u t : Cpu} {part all : List Access}
    (partRun : Replay base stop s part u) (complete : Replay base stop s all t)
    (shorter : part.length ≤ all.length) :
    ∃ suffix, all = part ++ suffix ∧ Replay base stop u suffix t := by
  induction partRun generalizing t all with
  | done s => exact ⟨all, by simp, complete⟩
  | @next state u i part live away fetched rest ih =>
    cases complete with
    | done => simp at shorter
    | @next _ t j tail live2 away2 fetched2 rest2 =>
      have same : i = j := Option.some.inj (fetched.symm.trans fetched2)
      subst j
      obtain ⟨suffix, split, runs⟩ := ih rest2 (by simpa using shorter)
      exact ⟨suffix, by simpa [split], runs⟩

theorem put_frame_after {base stop : Address} {a : Authority} {initial s t : Cpu} {events : List Access}
    (entry : Entry a initial) (baseEq : initial.rip = Discv5.SessionPut.X86_64.findTarget base)
    (run : Replay initial.rip stop s events t) (frame : Frame initial s.mem)
    (grants : ∀ e ∈ events, Granted a initial e) : Frame initial t.mem := by
  induction run with
  | done => exact frame
  | @next u v i tail live away fetched rest ih =>
    have grant := grants _ (List.mem_cons_self ..)
    have nextFrame := Discv5.SessionPut.X86_64.find_step_frame entry baseEq frame live
      (by simpa only [baseEq] using fetched) (fun p n h j hj => (grant.2.2 p n h j hj).1)
    exact ih nextFrame (fun e member => grants e (List.mem_cons_of_mem _ member))

theorem put_scan_prefix_window {base : Address} {a : Authority} {initial start final u : Cpu}
    {events : List Access} (entry : Entry a initial)
    (baseEq : initial.rip = Discv5.SessionPut.X86_64.findTarget base)
    (ready : LoopState initial start 13 0 slotCount)
    (scanRun : Replay initial.rip (continuation initial) start (scanTrace initial 0 slotCount) final)
    (segment : Replay initial.rip (continuation initial) start events u)
    (short : events.length ≤ (scanTrace initial 0 slotCount).length) :
    u.regs.rsp = spillAddress initial 7 ∨ u.regs.rsp = spillAddress initial 8 := by
  obtain ⟨suffix, split, rest⟩ := segment.prefix_put scanRun short
  have includes : ∀ e ∈ events, e ∈ scanTrace initial 0 slotCount := by
    intro e member; rw [split]; exact List.mem_append_left suffix member
  have grants : ∀ e ∈ events, Granted a initial e := by
    intro e member
    apply trace_granted entry
    unfold fullTrace
    exact List.mem_append_left _ (List.mem_append_right _ (includes e member))
  have images : ∀ v prior, Replay initial.rip (continuation initial) start prior v → prior.length ≤ events.length →
      ImageLoaded initial.rip v.mem ∧ Discv5.Model.ByteEqual.X86_64.ImageLoaded (target initial.rip) v.mem := by
    intro v prior run limit
    obtain ⟨sub, eq, _⟩ := run.prefix_put segment limit
    have subGrants : ∀ e ∈ prior, Granted a initial e := by
      intro e member; apply grants e; rw [eq]; exact List.mem_append_left sub member
    have frame := put_frame_after entry baseEq run ready.cursor.frame.outside subGrants
    exact ⟨Frame.caller entry frame, Frame.callee entry frame⟩
  have df : start.flags.df = false := by
    have same := congrArg (fun x : Cpu => x.flags.df) ready.cursor.stable
    exact same.trans entry.directionClear
  have adjacency : spillAddress initial 8 + 8#64 = spillAddress initial 7 := by
    rw [← spill_one_less initial 7, BitVec.sub_add_cancel]
  exact scan_replay_window segment df (Or.inl ready.stack) adjacency
    (fun e he => scan_window entry 0 slotCount (by omega) e (includes e he))
    (fun e he => scan_pc entry 0 slotCount e (includes e he)) rfl images
end Discv5.SessionFind.X86_64
