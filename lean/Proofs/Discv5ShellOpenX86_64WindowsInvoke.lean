import Proofs.Discv5ShellOpenX86_64WindowsNativeMemory

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

variable {old : Option UInt32}

abbrev entryReceipt (s : Cpu) (ep : UDPEndpoint) (c : Exchange) (op : Operation)
    (old : Option UInt32 := none) :=
  receipt (scratch s) ep (allocated c.replies) c old op

def Site.finish (site : Site) (s t : Cpu) (c : Exchange) (flags : Clobbers) (old : Option UInt32) :=
  resume c flags site.op old (site.entered s t)

theorem site_trace (e : Entry g ep s) (site : Site) (flags : Clobbers) (c : Exchange) (old : Option UInt32)
    (safe : (Observation.user (projected (layout ep s) site.index)).Within s) :
    TraceWithin s (requestTrace (layout ep s) flags site.index site.op (entryReceipt s ep c site.op old)) := by
  intro o hit
  simp only [requestTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact safe
  · exact ⟨site.op, rfl, rfl⟩
  · refine ⟨rfl, ?_, ?_, ?_, request_access e c site.op⟩
    · intro j fit
      left
      simpa only [BitVec.add_zero] using stack_span e (width := 656) (off := 0) (i := j)
        (by decide) (by omega)
    · change WritesSpan s (s.regs.rsp - 656 + 8) 32
      have origin : s.regs.rsp - 656 + 8 = localBase s + BitVec.ofNat 64 0 := by
        simp only [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      rw [origin]
      exact stackWrite e 0 32 (by decide)
    · intro j mem
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp mem
      exact item.1.isLt

set_option maxHeartbeats 650000 in
theorem invoke (site : Site) (p : Path ep s c flags t v site.index n log old) (e : Entry g ep s)
    (args : arguments (site.entered s t) site.op = request (scratch s) ep (allocated c.replies) site.op)
    (license : site.op = .lastError ↔ old.isSome = true) :
    Runs c flags s t (requestTrace (layout ep s) flags site.index site.op (entryReceipt s ep c site.op old))
      [entryReceipt s ep c site.op old] (site.finish s t c flags old) old (pending c.replies site.op) := by
  have call := site.called p e
  have fr : Frame s (site.entry s t) := LocalFrame.weak p.work.frame call.confined.localFrame
  have fetched := fetch_stub e fr site.op rfl
  have decoded : decode (Discv5.ShellReceive.X86_64.Linux.fetch (site.entry s t) 6) =
      some (importInstruction (displacement site.op)) := by rw [fetched, stub_decode]
  have jump := jump_stub e fr site.op p.work.live rfl
  have apiStep := Runs.native (s := site.entered s t) (owner := s) (c := c) (flags := flags) site.op
    p.work.live (e.targets site.op).2.2.2.1 rfl call.stack license (.done _)
  rw [args] at apiStep
  have stack : (site.entered s t).regs.rsp = s.regs.rsp - 656 := call.stack
  rw [stack] at apiStep
  have more := Runs.thunk (s := site.entry s t) (owner := s) (c := c) (flags := flags) site.op p.work.live (e.stubLive site.op) rfl fetched decoded jump apiStep
  exact call.run.append more

theorem Path.issue (site : Site) (p : Path ep s c flags t v site.index n log old) (e : Entry g ep s)
    (args : arguments (site.entered s t) site.op = request (scratch s) ep (allocated c.replies) site.op)
    (license : site.op = .lastError ↔ old.isSome = true := by decide) :
    Path ep s c flags (site.finish s t c flags old) v site.after (n + 3)
      (log ++ [entryReceipt s ep c site.op old]) (pending c.replies site.op) := by
  have call := site.called p e
  have stack : (site.entered s t).regs.rsp = s.regs.rsp - 656 := call.stack
  have mem : Confined s t.mem (site.finish s t c flags old).mem := by
    change Confined s t.mem ((flags site.op).writeHome (site.entered s t).regs.rsp
      (applyWrites (site.entered s t).mem (writes c (arguments (site.entered s t) site.op))))
    rw [args, stack]
    exact call.confined.trans ((edits_confined _ _ (fun _ _ => request_inside e c site.op)).trans
      (home_confined e _ _))
  have work : Working s (site.finish s t c flags old) v := by
    refine p.work.confined e p.work.live ?_ rfl rfl rfl mem
    change (site.entered s t).regs.rsp + 8 = t.regs.rsp
    rw [stack, p.work.stack, localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  obtain ⟨prior, run, bound, safe, guide⟩ := p.body
  have more : Guide (layout ep s) c.replies flags site.index.val
      (requestTrace (layout ep s) flags site.index site.op (entryReceipt s ep c site.op old))
      [entryReceipt s ep c site.op old] site.after.val :=
    .native site.index site.op _ site.facts.2.2.2.1 (by rw [site.facts.2.2.1]; exact .done _)
  exact ⟨work, call.stored, _, run.append (invoke site p e args license),
    by rw [List.length_append]; exact Nat.add_le_add_right bound 3,
    safe.append (site_trace e site flags c old call.safe), guide.append more⟩

theorem Site.low (site : Site) :
    ((site.finish s t c flags old).regs.rax).truncate 32 = (returned c.replies old site.op).truncate 32 := by
  change (result c flags site.op old).truncate 32 = _
  unfold result
  split
  · rfl
  · exact BitVec.setWidth_append_eq_right

end Discv5.ShellOpen.X86_64.Windows
