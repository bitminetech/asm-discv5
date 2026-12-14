import Proofs.Discv5ShellSendX86_64WindowsDatagram
import Proofs.Discv5ShellSendX86_64WindowsReturn

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_word_unchanged)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 5500
set_option maxHeartbeats 1200000

def destinationTrace (s : Cpu) : List Observation :=
  headTrace s ++ dispatchTrace s ++ childSetupTrace s ++
    (Discv5.ShellSockaddr.X86_64.nativeTrace .windows (childEntry s)).map Observation.child ++
    routeTrace s

theorem event_store {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s) (phase : Phase)
    (live : v.ms = none) (stable : Frame api s v) (saved : Linux.Saved s v)
    (event : Linux.encodeEvent s v {}) (pc : v.rip = s.rip + 141)
    (pointer : v.regs.r12 = s.regs.rdx) :
    let w := Linux.storeError s v
    ∃ trace, Replay api g table socket s.rip (continuation s) phase v trace [] phase w ∧
      trace.length = 1 ∧ Frame api s w ∧ Linux.Saved s w ∧
      Linux.encodeEvent s w {error := UInt64.ofBitVec v.regs.r13} ∧
      w.rip = s.rip + 146 ∧ trace = storeTrace s := by
  let ea : Ea := {base := some .r12, disp := 16}
  have addr : ea.addr v (v.rip + 5#64) = s.regs.rdx + 16#64 := by
    simp [ea, Ea.addr, Ea.offset, Regs.get, pointer]
  have exec : step ⟨.mov .q (.mem ea) (.reg .r13), 5⟩ v = Linux.storeError s v := by
    rw [step_mov_mem_reg .q ea .r13 live rfl, addr]
    simp [Linux.storeError, Cpu.getReg, Regs.get, Value.trunc_q]
  have write := entry.userStep stable (.wrapper ⟨35, by decide⟩) pc live exec phase
  have inEvent (i : Nat) (fit : i < 8) :
      (Linux.eventRegion s).Contains (s.regs.rdx + 16#64 + BitVec.ofNat 64 i) :=
    shift_span (entry.dataValid (Linux.eventRegion s) (by simp [writableRegions]))
      (off := 16) (width := 8) (by change 16 + 8 ≤ 24; decide) i fit
  refine ⟨_, .extend write (.empty _ _), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a outside
    change (v.mem.writeN (s.regs.rdx + 16) v.regs.r13 8).read a = _
    rw [writeN_outside, stable a outside]
    intro i hi eq
    exact outside (.inr (eq ▸ inEvent i hi))
  · intro i hi
    refine Eq.trans ?_ (saved i hi)
    apply read_word_unchanged
    intro j hj
    apply writeN_outside
    intro k hk eq
    have inFrame := spill_span entry (n := i + 1) (by omega) (by omega) hj
    exact stack_separate_event entry _ inFrame (eq ▸ inEvent k hk)
  · have preserve (n : Nat) (fit : n + 8 ≤ 16) :
        (Linux.storeError s v).mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 n) =
          v.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 n) := by
      apply read_word_unchanged
      intro i hi
      apply writeN_outside
      intro j hj eq
      change s.regs.rdx + BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        s.regs.rdx + 16#64 + BitVec.ofNat 64 j at eq
      have offsets : BitVec.ofNat 64 (n + i) = BitVec.ofNat 64 (16 + j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
          show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add] at eq
        bv_omega
      change j < 8 at hj
      have values := congrArg BitVec.toNat offsets
      simp only [BitVec.toNat_ofNat] at values
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at values
      omega
    have size := preserve 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at size
    exact ⟨size.trans event.1, (preserve 8 (by decide)).trans event.2.1,
      Discv5.Bucket.X86_64.read_write_word _ _ _⟩
  · change v.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · change [Observation.ordinary ⟨v.rip, 5, none, some (ea.addr v (v.rip + 5#64), 8)⟩] = _
    rw [addr, pc]
    rfl

theorem rejects_to_return {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s) (phase : Phase)
    (live : v.ms = none) (stable : Frame api s v) (saved : Linux.Saved s v)
    (event : Linux.encodeEvent s v {}) (pc : v.rip = s.rip + 141)
    (sp : v.regs.rsp = s.regs.rsp - 232) (pointer : v.regs.r12 = s.regs.rdx) :
    ∃ trace t, Replay api g table socket s.rip (continuation s) phase v trace [] phase t ∧
      trace.length = 10 ∧ Returned api s t ∧
      Linux.encodeEvent s t {error := UInt64.ofBitVec v.regs.r13} ∧ trace = storeTrace s ++ returnTailTrace s := by
  obtain ⟨store, writes, one, afterFrame, afterSaved, afterEvent, next, storeEq⟩ :=
    event_store entry phase live stable saved event pc pointer
  obtain ⟨tail, t, returns, length, sameMem, abi, tailEq⟩ :=
    tail_replay (v := Linux.storeError s v) entry phase live afterFrame sp next afterSaved
  refine ⟨store ++ tail, t, writes.append returns, by simp [one, length], abi, ?_, by rw [storeEq, tailEq]⟩
  exact Linux.event_copy _ sameMem afterEvent

theorem rejects_action_kind {api g table socket s kind}
    (entry : ScopedEntry api g table socket (.other kind) s) :
    ∃ trace t, Finished api g table socket s t trace [] ∧ trace.length = 26 ∧
      Returned api s t ∧ Linux.encodeEvent s t {error := 10022} ∧
      trace = headTrace s ++ dispatchTrace s ++ storeTrace s ++ returnTailTrace s := by
  obtain ⟨start, pre, startLength, head⟩ := preamble entry
  obtain ⟨test, discriminate, testLength, dispatchObserved⟩ := dispatch entry
  have actualKind : Linux.actionKind s = kind.toBitVec := entry.actionEncoded
  have notSend : Linux.actionKind s ≠ 1#64 := by
    rw [actualKind]
    intro equal
    exact entry.checkedAction (congrArg UInt64.ofBitVec equal)
  have pc : (startingBranch s).rip = s.rip + 141 := by
    simp [startingBranch, Cpu.setRip, notSend]
  obtain ⟨tail, t, returns, tailLength, abi, event, tailObserved⟩ := rejects_to_return entry .idle
    (v := startingBranch s) entry.live (event_frame entry 3 (by decide)) (initialized_saved entry 3 (by decide))
    (Linux.event_initialized s) pc rfl rfl
  exact ⟨(start ++ test) ++ tail, t, ⟨.idle, (pre.append discriminate).append returns, abi.pc⟩,
    by simp [startLength, testLength, tailLength], abi, event, by
      simp only [head, dispatchObserved, tailObserved, List.append_assoc]⟩

theorem rejects_address_family {api g table socket s endpoint payload}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (invalid : (datagramLayout socket endpoint).length = 0) :
    ∃ trace t, Finished api g table socket s t trace [] ∧ trace.length ≤ 59 ∧
      Returned api s t ∧ Linux.encodeEvent s t {error := 10047} ∧
      trace = destinationTrace s ++ storeTrace s ++ returnTailTrace s := by
  obtain ⟨_, start, startLen, startObserved⟩ := preamble entry
  obtain ⟨_, kind, kindLen, kindObserved⟩ := dispatch entry
  obtain ⟨_, call, callLen, callObserved⟩ := walkToChild entry
  obtain ⟨child, _, childRun, childLen, prepared, atChildReturn, layout, _, childSaved, childEvent, childObserved⟩ := child_outcome entry
  obtain ⟨_, family, familyLen, familyObserved⟩ := destination_step entry prepared atChildReturn
  have zero : child.regs.rax = 0#64 := by rw [layout, invalid]
  have pc : (routeDestination child).rip = s.rip + 141 := by
    simp [routeDestination, testDestination, setFamilyError, Cpu.setRip, zero, atChildReturn, BitVec.add_assoc]
  obtain ⟨_, t, returns, tailLen, abi, event, tailObserved⟩ := rejects_to_return entry .idle
    (v := routeDestination child) prepared.live prepared.frame childSaved childEvent pc prepared.stack prepared.event
  have full := start.append (kind.append (call.append ((Replay.extend childRun (.empty _ _)).append
    (family.append returns))))
  refine ⟨_, t, ⟨.idle, full, abi.pc⟩, ?_, abi, event, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_nil]
    omega
  · simp only [destinationTrace, startObserved, kindObserved, callObserved, childObserved,
      familyObserved, tailObserved, List.append_nil, List.append_assoc]

end Discv5.ShellSend.X86_64.Windows
