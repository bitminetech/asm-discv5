import Requirements.Discv5SendPacketX86_64
import Proofs.Discv5SendPacketX86_64Copy

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spillRegister spills writeN_outside read_word_unchanged)
open Discv5.Action.X86_64 (group_span)
open Discv5.Copy.X86_64 (readBytes)

set_option maxRecDepth 6500
set_option maxHeartbeats 9000000

def Saved (s : Cpu) (m : Mem) : Prop :=
  ∀ i < 6, m.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i)

theorem action_saved {g : Grants} {actual : Nat} {s : Cpu} {m : Mem}
    (entry : Entry g actual s) (boundary : Boundary s m) : Saved s m := by
  intro i fit
  have eq : m.readSize .q (spillAddress s (i + 1)) = (spills s 6).readSize .q (spillAddress s (i + 1)) := by
    apply read_word_unchanged
    intro j hi
    have owned := spill_span entry (show 0 < i + 1 by omega) (show i + 1 ≤ 8 by omega) j hi
    rw [boundary _ (stack_apart entry _ owned)
      (fun box => (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 _ box owned), action_spill]
    exact writeN_outside _ _ _ _ 8 (separate_spills entry (by omega) (by decide : 8 ≤ 8) (by omega) j hi)
  exact eq.trans (saved_spill entry 6 (by decide) fit)

theorem outer_frame {g : Grants} {actual : Nat} {s : Cpu} {m : Mem} (entry : Entry g actual s)
    (boundary : Boundary s m) : AuthorityFrame s m :=
  boundary.bodyFrame entry

theorem return_saved (s u : Cpu) :
    ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → (returned s u).regs.get r = s.regs.get r := by
  intro r hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem action_return_stack (s : Cpu) :
    (actionEntryState s).regs.rsp + 8#64 = spillAddress s 7 := by
  change spillAddress s 8 + 8#64 = _
  rw [← Discv5.Bucket.X86_64.spill_one_less s 7, BitVec.sub_add_cancel]

theorem returned_memory (s u : Cpu) : (returned s u).mem = u.mem := by
  dsimp only [returned, popState, gapRemoved, arithmeticAt, registerAt]

def ReturnedEffects (s u : Cpu) : Prop :=
  u.flags.df = s.flags.df ∧ u.fsBase = s.fsBase ∧ u.gsBase = s.gsBase ∧ u.oracle.bits = s.oracle.bits

theorem returned_effects {s u : Cpu} (effects : ReturnedEffects s u) :
    ReturnedEffects s (returned s u) := by
  dsimp only [ReturnedEffects, returned, popState, gapRemoved, arithmeticAt, registerAt]
  exact effects

theorem rejected_effects {s v : Cpu} (effects : ReturnedEffects s v) :
    ReturnedEffects s (rejectState s v) := by
  dsimp only [ReturnedEffects, rejectState, tested, Cpu.setRip]
  exact effects

theorem action_effects_bridge (s v : Cpu) (effect : ReturnedEffects (actionEntryState s) v) :
    ReturnedEffects s v := by
  dsimp only [ReturnedEffects, actionEntryState, beforeAction, alignedLength, adjusted,
    lengthLoaded, packetLocated, endpointSaved, scratchSaved, registerAt, Flags.logic,
    Flags.sub, Flags.fromResult, Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush] at effect
  exact effect

structure Rejected (s : Cpu) (trace : Transcript) (t : Cpu) where
  actionOut : Cpu
  exitState : t = returned s (rejectState s actionOut)
  before : trace.before = enterTrace s
  branch : trace.payload = [plain s 15, plain s 16]
  endpointCopy : trace.endpointCopy = []
  packetSetup : trace.packetSetup = []
  packetCopy : trace.copy = []
  after : trace.after = returnTrace s
  actionRun : Discv5.Action.X86_64.Completed (actionEntryState s) actionOut trace.action
  completed : Completed s t trace
  bound : trace.length ≤ 2740
  live : t.ms = none
  pc : t.rip = continuation s
  sp : t.regs.rsp = s.regs.rsp + 8#64
  registers : ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r
  effects : ReturnedEffects s t
  rollback : ∀ a, ¬LocalWrite s a → t.mem.read a = s.mem.read a

theorem rejected_run {g : Grants} {actual : Nat} {s : Cpu} (action : CheckedAction)
    (entry : Entry g actual s) (rejected : ¬Fits s) :
    ∃ t trace, Nonempty (Rejected s trace t) := by
  let u := actionEntryState s
  have valid := action_entry entry
  obtain ⟨v, ta, acted, actionLength, _⟩ := action.termination g actual u valid
  obtain ⟨pc, live, sp, _⟩ := action.abi g actual u v ta valid acted
  have effects : ReturnedEffects s v :=
    action_effects_bridge s v (action.effects g actual u v ta valid acted)
  obtain ⟨boundary, data⟩ := checked_result entry (action.reference g actual u v ta valid acted)
  rw [if_neg rejected] at data
  have frame := outer_frame entry boundary
  have tested := reject_branch entry frame live (pc.trans (action_continuation s)) data.1
  let w := rejectState s v
  have ready : ReturnReady s w :=
    ⟨rfl, live, sp.trans (action_return_stack s), frame, action_saved entry boundary⟩
  let t := returned s w
  let trace : Transcript := ⟨enterTrace s, ta, [plain s 15, plain s 16], [], [], [], returnTrace s⟩
  have finished : Completed s t trace :=
    .dropped (a := u) (b := v) (c := w) (t := t) (before := enterTrace s)
      (branch := [plain s 15, plain s 16]) (after := returnTrace s) (action := ta)
      (prepare entry) rfl (action_continuation s) acted data.1 tested rfl rfl (return_path entry ready) rfl
  refine ⟨t, trace, ⟨v, rfl, rfl, rfl, rfl, rfl, rfl, rfl, acted, finished, ?_, ?_, rfl, rfl,
    return_saved s w, returned_effects (rejected_effects effects), ?_⟩⟩
  · change 25 + ta.length + 0 + 0 ≤ 2740
    change ta.length ≤ 40 + Discv5.Action.X86_64.size u at actionLength
    rw [request_size entry] at actionLength
    have bounds := (packet_length_bounds (packetLength s)).2.1
    have limit := entry.lengthLimit
    omega
  · change (popState s w 6).ms = none
    rw [pop_state_live]
    exact live
  · intro a outside
    rw [returned_memory]
    change v.mem.read a = s.mem.read a
    exact (data.2 a (fun h => outside (.inr h))).trans (action_frame entry a (fun h => outside (.inl h)))

end Discv5.SendPacket.X86_64
