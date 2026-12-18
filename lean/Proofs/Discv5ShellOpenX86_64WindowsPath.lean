import Proofs.Discv5ShellOpenX86_64WindowsGuide

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

open Discv5.Bucket.X86_64 (spillAddress spills offset_in)
open Discv5.ShellReceive.X86_64.Linux (saved_word fetch)

set_option maxRecDepth 4096

structure Working (s t : Cpu) (v : Surface) : Prop where
  live : t.ms = none
  stack : t.regs.rsp = localBase s
  input : t.regs.rbx = s.regs.rdi
  ctx : t.regs.rbp = s.regs.rsi
  event : t.regs.r12 = s.regs.rdx
  frame : Frame s t
  saved : SavedWords s t.mem
  tail : Tail s t
  output : inspect s t = v

structure Path (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers)
    (t : Cpu) (v : Surface) (i : Slot) (n : Nat) (log : List Receipt) (pending : Option UInt32 := none) : Prop where
  work : Working s t v
  pc : t.rip = pcAt s.rip i
  body : ∃ trace, Replay c flags s (savedEvent s) trace log t none pending ∧
    trace.length ≤ n ∧ TraceWithin s trace ∧ Guide (layout ep s) c.replies flags 10 trace log i.val

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

theorem start (e : Entry g ep s) (c : Exchange) (flags : Clobbers) :
    Path ep s c flags (savedEvent s) (inspect s (savedEvent s)) 10 0 [] := by
  obtain ⟨_, _, _, live, _, _, _, pc, _, _, _, mem, src, ctx, evt, stack⟩ := setup_facts e
  refine ⟨⟨live, stack, src, ctx, evt, ?_, ?_, ?_, rfl⟩, pc,
    [], .done _, Nat.le_refl _, by simp [TraceWithin], .done _⟩
  · intro a h
    rw [mem]
    exact spill_frame e 6 (by decide) a h
  · rw [mem]
    exact fun _ h => saved_word (by have := e.stackRoom; omega) 6 (by decide) h
  · intro j _ hi
    rw [mem]
    have inside := offset_in (e.regionsValid (context s) (by simp)) hi
    have keep (k : Nat) (le : k ≤ 6) : (spills s k).read (s.regs.rsi + BitVec.ofNat 64 j) =
        s.mem.read (s.regs.rsi + BitVec.ofNat 64 j) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold spills Mem.writeSize
        rw [Discv5.Bucket.X86_64.writeN_outside, ih (by omega)]
        intro l fit eq
        exact e.frameApart _ (spill_span e (n := k + 1) (by omega) (by omega) fit) (eq ▸ inside)
    exact keep 6 (by decide)

theorem Working.same (w : Working s t v) (live : u.ms = none)
    (sp : u.regs.rsp = t.regs.rsp) (src : u.regs.rbx = t.regs.rbx)
    (ctx : u.regs.rbp = t.regs.rbp) (evt : u.regs.r12 = t.regs.r12) (mem : u.mem = t.mem) :
    Working s u v := by
  refine ⟨live, sp.trans w.stack, src.trans w.input, ctx.trans w.ctx, evt.trans w.event, ?_,
    mem.symm ▸ w.saved, ?_, ?_⟩
  · intro a h
    rw [mem]
    exact w.frame a h
  · intro j lo hi
    rw [mem]
    exact w.tail j lo hi
  · unfold inspect; rw [mem]; exact w.output

theorem Working.cell (w : Working s t v) (e : Entry g ep s) (k : Cell) (x : Val)
    (live : u.ms = none) (regs : u.regs = t.regs)
    (mem : u.mem = t.mem.writeSize .q (k.addr s) x) :
    Working s u (putCell v k x) := by
  have kept : LocalFrame s t.mem u.mem := by
    rw [mem]
    exact local_write _ _ _ _ (fun _ h => k.localWrite e h)
  refine ⟨live, by rw [regs]; exact w.stack, by rw [regs]; exact w.input, by rw [regs]; exact w.ctx,
    by rw [regs]; exact w.event, LocalFrame.weak w.frame kept, w.saved.preserve e kept,
    w.tail.cell e k mem, storeCells e w.output k x mem⟩

theorem ordinaryPending {c flags} (old : Option UInt32) {g ep s t u} (e : Entry g ep s)
    (i : Slot) (insn : Instr) (meaning : instruction i = insn)
    (live : t.ms = none) (frame : Frame s t) (pc : t.rip = pcAt s.rip i)
    (retired : step insn t = u) :
    Replay c flags s t [.user (observe t insn)] [] u old old := by
  have running : t.rip ≠ continuation s := by
    intro same
    exact e.returnOutside (.inl (same ▸ (pc.symm ▸ inText e.codeValid i)))
  have bytes := actual_fetch e frame i pc
  have decoded : decode (fetch t widths[i.val]!) = some insn := by
    rw [bytes, decoded i, meaning]
  exact .ordinary i insn live running pc bytes decoded retired (.done u)

theorem Path.advance {old} (p : Path ep s c flags t v i n log old) (e : Entry g ep s)
    {v' : Surface} (j : Slot) (ins : Instr)
    (meaning : instruction i = ins)
    (exec : step ins t = u)
    (work : Working s u v') (edge : u.rip = pcAt s.rip j)
    (obs : observe t ins = projected (layout ep s) i)
    (access : AccessWithin s (projected (layout ep s) i))
    (user : regular i.val = true) (succ : next (layout ep s) c.replies i.val = j.val) :
    Path ep s c flags u v' j (n + 1) log old := by
  obtain ⟨trace, replay, bound, safe, guide⟩ := p.body
  have one := ordinaryPending (c := c) (flags := flags) old e i ins meaning p.work.live p.work.frame p.pc exec
  rw [obs] at one
  have grant : (Observation.user (projected (layout ep s) i)).Within s :=
    ⟨parent_fetch_within (slot := i) e rfl (slot_bounds i), access⟩
  have more : Guide (layout ep s) c.replies flags i.val [.user (projected (layout ep s) i)] [] j.val :=
    .ordinary i user (succ ▸ .done _)
  refine ⟨work, edge, trace ++ [.user (projected (layout ep s) i)], ?_, ?_,
    safe.append (.single grant), ?_⟩
  · simpa only [List.append_nil] using replay.append one
  · simp only [List.length_append, List.length_singleton]; omega
  · simpa only [List.append_nil] using guide.append more

theorem Path.weaken (p : Path ep s c flags t v i n log) {m : Nat} (le : n ≤ m) :
    Path ep s c flags t v i m log := by
  obtain ⟨trace, replay, bound, safe, guide⟩ := p.body
  exact ⟨p.work, p.pc, trace, replay, Nat.le_trans bound le, safe, guide⟩

end Discv5.ShellOpen.X86_64.Windows
