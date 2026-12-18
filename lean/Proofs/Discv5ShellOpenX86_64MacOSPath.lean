import Proofs.Discv5ShellOpenX86_64MacOSGuide

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

open Discv5.Bucket.X86_64 (spillAddress spills offset_in)
open Discv5.ShellReceive.X86_64.Linux (saved_word)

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

def operation : Call → Operation
  | .errnoAddress => .errnoAddress
  | .socket .. => .socket
  | .setOption .. => .setOption
  | .bind .. => .bind
  | .name .. => .name
  | .close .. => .close

def visited (log : List Receipt) := log.map fun receipt => operation receipt.call

def Pending (s t : Cpu) (log : List Receipt) : Prop :=
  ∀ op, op ∉ visited log → t.mem.readSize .q (pointer s.rip op) = initialTarget s.rip op

omit host in
theorem imported (op : Operation) : op ∈ imports := by cases op <;> simp [imports]

theorem slotMember (s : Cpu) (op : Operation) : slotRegion s.rip op ∈ systemWrites s :=
  List.mem_append_right _ (List.mem_map_of_mem (imported op))

theorem slotInside {g ep s} (e : Entry g ep s) (op : Operation) {j : Nat} (hj : j < 8) :
    (slotRegion s.rip op).Contains (pointer s.rip op + BitVec.ofNat 64 j) :=
  offset_in (e.loaderValid _ (List.mem_append_right _ (slotMember s op))) hj

theorem slotOutside {g ep s} (e : Entry g ep s) (op : Operation) {j : Nat} (hj : j < 8)
    {r : Region} (mem : r ∈ [frame s.regs.rsp, context s, eventRegion s]) :
    ¬ r.Contains (pointer s.rip op + BitVec.ofNat 64 j) :=
  e.systemApart _ (slotMember s op) _ mem _ (slotInside e op hj)

theorem Pending.local {g ep s t u log} (prior : Pending s t log) (e : Entry g ep s)
    (only : LocalFrame s t.mem u.mem) : Pending s u log := by
  intro op unused
  refine Eq.trans ?_ (prior op unused)
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j hj
  apply only
  rintro (inside | ctx | event)
  · apply slotOutside e op hj (r := frame s.regs.rsp) (by simp)
    exact ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (Nat.add_le_add_left (by decide : 160 ≤ 208) _)⟩
  · exact slotOutside e op hj (by simp) ctx
  · exact slotOutside e op hj (by simp) event

structure Path (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers)
    (t : Cpu) (v : Surface) (i : Slot) (n : Nat) (log : List Receipt) : Prop where
  work : Working s t v
  pc : t.rip = pcAt s.rip i
  pending : Pending s t log
  body : ∃ trace, Replay c flags s.rip (continuation s) s.regs.rsp (savedEvent s) trace log t ∧
    trace.length ≤ n ∧ TraceWithin s trace ∧ Guide (layout ep s) c.replies 10 trace log i.val

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

theorem start (e : Entry g ep s) (c : Exchange) (flags : Clobbers) :
    Path ep s c flags (savedEvent s) (inspect s (savedEvent s)) 10 0 [] := by
  obtain ⟨_, _, _, live, _, _, _, pc, _, _, _, mem, src, ctx, evt, stack⟩ := setup_facts e
  refine ⟨⟨live, stack, src, ctx, evt, ?_, ?_, ?_, rfl⟩, pc, ?_,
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
  · intro op _
    rw [mem, ← e.slots op]
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    have keep (k : Nat) (le : k ≤ 6) : (spills s k).read (pointer s.rip op + BitVec.ofNat 64 j) =
        s.mem.read (pointer s.rip op + BitVec.ofNat 64 j) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold spills Mem.writeSize
        rw [Discv5.Bucket.X86_64.writeN_outside, ih (by omega)]
        intro l fit eq
        exact slotOutside e op hj (r := frame s.regs.rsp) (by simp)
          (eq ▸ spill_span e (n := k+1) (by omega) (by omega) fit)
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

theorem Path.advance (p : Path ep s c flags t v i n log) (e : Entry g ep s)
    {v' : Surface} (j : Slot) (ins : Instr)
    (meaning : instruction i = ins)
    (exec : step ins t = u)
    (work : Working s u v') (edge : u.rip = pcAt s.rip j)
    (obs : observe t ins = projected (layout ep s) i)
    (access : AccessWithin s (projected (layout ep s) i))
    (user : regular i.val = true) (succ : next (layout ep s) c.replies i.val = j.val)
    (localOnly : LocalFrame s t.mem u.mem := by intros; rfl) :
    Path ep s c flags u v' j (n + 1) log := by
  obtain ⟨trace, replay, bound, safe, guide⟩ := p.body
  have one := ordinary_step (c := c) (flags := flags) e i ins meaning p.work.live p.work.frame p.pc exec
  rw [obs] at one
  have grant : (Observation.user (projected (layout ep s) i)).Within s :=
    ⟨parent_fetch_within (slot := i) e rfl (slot_bounds i), access⟩
  have more : Guide (layout ep s) c.replies i.val [.user (projected (layout ep s) i)] [] j.val :=
    .ordinary i user (succ ▸ .done _)
  refine ⟨work, edge, p.pending.local e localOnly, trace ++ [.user (projected (layout ep s) i)], ?_, ?_,
    safe.append (.single grant), ?_⟩
  · simpa only [List.append_nil] using replay.append one
  · simp only [List.length_append, List.length_singleton]; omega
  · simpa only [List.append_nil] using guide.append more

theorem Path.weaken (p : Path ep s c flags t v i n log) {m : Nat} (le : n ≤ m) :
    Path ep s c flags t v i m log := by
  obtain ⟨trace, replay, bound, safe, guide⟩ := p.body
  exact ⟨p.work, p.pc, p.pending, trace, replay, Nat.le_trans bound le, safe, guide⟩

end Discv5.ShellOpen.X86_64.MacOS
