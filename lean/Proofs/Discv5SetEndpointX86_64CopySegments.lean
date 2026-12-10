import Proofs.Discv5SetEndpointX86_64EntryTransition

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option linter.unusedSimpArgs false

/-- Between two caller retirements, the linked Copy trace returns at most once. -/
def CopySegmentSafe : Bool → List Discv5.EntrySet.X86_64.Event → Prop
  | _, [] => True
  | _, .caller _ :: rest => CopySegmentSafe false rest
  | seen, .copy e :: rest =>
    if e.width = 1 then seen = false ∧ CopySegmentSafe true rest
    else CopySegmentSafe seen rest

theorem CopySegmentSafe.suffix {seen : Bool} {before after : List Discv5.EntrySet.X86_64.Event}
    (safe : CopySegmentSafe seen (before ++ after)) : ∃ b, CopySegmentSafe b after := by
  induction before generalizing seen with
  | nil => exact ⟨seen, safe⟩
  | cons e tail ih =>
    cases e with
    | caller event => exact ih safe
    | copy event =>
      by_cases ret : event.width = 1
      · have step : seen = false ∧ CopySegmentSafe true (tail ++ after) := by
          simpa [CopySegmentSafe, ret] using safe
        exact ih step.2
      · exact ih (by simpa [CopySegmentSafe, ret] using safe)

theorem CopySegmentSafe.no_more {events : List Discv5.Copy.X86_64.Observation}
    {after : List Discv5.EntrySet.X86_64.Event}
    (safe : CopySegmentSafe true (events.map Discv5.EntrySet.X86_64.Event.copy ++ after)) :
    (events.filter (fun e => e.width == 1)).length = 0 := by
  induction events with
  | nil => rfl
  | cons e tail ih =>
    by_cases ret : e.width = 1
    · simp [CopySegmentSafe, ret] at safe
    · have rest : CopySegmentSafe true (tail.map Discv5.EntrySet.X86_64.Event.copy ++ after) := by
        simpa [CopySegmentSafe, ret] using safe
      simpa [ret] using ih rest

theorem CopySegmentSafe.segment {seen : Bool} {events : List Discv5.Copy.X86_64.Observation}
    {after : List Discv5.EntrySet.X86_64.Event}
    (safe : CopySegmentSafe seen (events.map Discv5.EntrySet.X86_64.Event.copy ++ after)) :
    (events.filter (fun e => e.width == 1)).length ≤ 1 := by
  induction events generalizing seen with
  | nil => simp
  | cons e tail ih =>
    by_cases ret : e.width = 1
    · have step : seen = false ∧ CopySegmentSafe true (tail.map Discv5.EntrySet.X86_64.Event.copy ++ after) := by
        simpa [CopySegmentSafe, ret] using safe
      have rest := step.2
      have count := CopySegmentSafe.no_more rest
      simp [ret, count]
    · have rest : CopySegmentSafe seen (tail.map Discv5.EntrySet.X86_64.Event.copy ++ after) := by
        simpa [CopySegmentSafe, ret] using safe
      simpa [ret] using ih rest

theorem CopySegmentSafe.nonreturn_prefix {seen : Bool}
    {events : List Discv5.Copy.X86_64.Observation} {after : List Discv5.EntrySet.X86_64.Event}
    (noReturn : ∀ e ∈ events, e.width ≠ 1) (safe : CopySegmentSafe seen after) :
    CopySegmentSafe seen (events.map Discv5.EntrySet.X86_64.Event.copy ++ after) := by
  induction events with
  | nil => exact safe
  | cons e tail ih =>
    have head : e.width ≠ 1 := noReturn e (by simp)
    have rest := ih (by intro e h; exact noReturn e (by simp [h]))
    simpa [CopySegmentSafe, head] using rest

theorem CopySegmentSafe.call_trace (base dst src stack : Val) (n : Nat)
    {after : List Discv5.EntrySet.X86_64.Event} (safe : CopySegmentSafe true after) :
    CopySegmentSafe false ((Discv5.Copy.X86_64.callTrace base dst src stack n).map
      Discv5.EntrySet.X86_64.Event.copy ++ after) := by
  have copyOnly : ∀ e ∈ Discv5.Copy.X86_64.copyTrace base dst src n, e.width ≠ 1 := by
    simp [Discv5.Copy.X86_64.copyTrace]
  have tail : CopySegmentSafe false ((Discv5.Copy.X86_64.copyTrace base dst src n).map
      Discv5.EntrySet.X86_64.Event.copy ++
        [Discv5.EntrySet.X86_64.Event.copy ⟨base+3,2,none,none⟩,
         Discv5.EntrySet.X86_64.Event.copy ⟨base+5,3,none,none⟩,
         Discv5.EntrySet.X86_64.Event.copy ⟨base+8,1,some (stack,8),none⟩] ++ after) := by
    rw [List.append_assoc]
    apply CopySegmentSafe.nonreturn_prefix copyOnly
    simpa [CopySegmentSafe] using safe
  simpa [Discv5.Copy.X86_64.callTrace, CopySegmentSafe, List.map_append, List.append_assoc] using tail

def callerOnly : Discv5.EntrySet.X86_64.Event → Bool
  | .caller _ => true
  | .copy _ => false

theorem CopySegmentSafe.caller_prefix {events after : List Discv5.EntrySet.X86_64.Event}
    (only : ∀ e ∈ events, callerOnly e = true) (safe : CopySegmentSafe false after) :
    CopySegmentSafe false (events ++ after) := by
  induction events with
  | nil => exact safe
  | cons e tail ih =>
    cases e with
    | caller event =>
      exact ih (by intro e h; exact only e (by simp [h]))
    | copy event =>
      have impossible := only (.copy event) (by simp)
      simp [callerOnly] at impossible

theorem key_caller_only (base leftBase rightBase : Val) (left right : List UInt8) (i n : Nat) :
    ∀ e ∈ Discv5.EntrySet.X86_64.keyRetirement base leftBase rightBase left right i n, callerOnly e = true := by
  induction n generalizing i with
  | zero =>
    simp only [Discv5.EntrySet.X86_64.keyRetirement]
    split <;> simp [Discv5.EntrySet.X86_64.marked, callerOnly]
  | succ n ih =>
    simp only [Discv5.EntrySet.X86_64.keyRetirement]
    split <;> split <;> simp [Discv5.EntrySet.X86_64.marked, callerOnly]
    all_goals simpa only [callerOnly] using ih (i+1)

theorem scan_caller_only (initial : Cpu) (key : List UInt8) (i : Nat)
    (entries : List Discv5.EntrySet.Entry) :
    ∀ e ∈ Discv5.EntrySet.X86_64.scanRetirement initial key i entries, callerOnly e = true := by
  induction entries generalizing i with
  | nil => simp [Discv5.EntrySet.X86_64.scanRetirement, Discv5.EntrySet.X86_64.marked, callerOnly]
  | cons entry tail ih =>
    simp only [Discv5.EntrySet.X86_64.scanRetirement]
    split <;> simp only [List.forall_mem_append] <;>
      simp [Discv5.EntrySet.X86_64.marked, callerOnly]
    all_goals try constructor
    all_goals first
      | simpa only [callerOnly] using key_caller_only initial.rip _ _ entry.key key 0 _
      | simpa only [callerOnly] using ih (i+1)

theorem search_caller_only (initial : Cpu) :
    ∀ e ∈ Discv5.EntrySet.X86_64.entrySearchEvents initial, callerOnly e = true := by
  simp only [Discv5.EntrySet.X86_64.entrySearchEvents, List.forall_mem_append]
  constructor
  · constructor
    · simp only [Discv5.EntrySet.X86_64.prologueEvents, List.forall_mem_append]
      simp [Discv5.EntrySet.X86_64.saveTrace, Discv5.EntrySet.X86_64.marked, callerOnly]
    · simp [Discv5.EntrySet.X86_64.searchEvents, Discv5.EntrySet.X86_64.marked, callerOnly]
  · exact scan_caller_only _ _ _ _

theorem install_segment_safe (initial : Cpu) (i : Nat)
    {after : List Discv5.EntrySet.X86_64.Event} (safe : CopySegmentSafe false after) :
    CopySegmentSafe false (Discv5.EntrySet.X86_64.installEvents initial i ++ after) := by
  simp only [Discv5.EntrySet.X86_64.installEvents, Discv5.EntrySet.X86_64.installPrefixEvents,
    Discv5.EntrySet.X86_64.leafPayloadEvents, List.append_assoc, List.map_cons, List.map_nil,
    Discv5.EntrySet.X86_64.marked]
  apply CopySegmentSafe.call_trace
  apply CopySegmentSafe.call_trace
  simpa [CopySegmentSafe, Discv5.EntrySet.X86_64.marked] using safe

theorem shift_segment_safe (initial : Cpu) (j n : Nat)
    {after : List Discv5.EntrySet.X86_64.Event} (safe : CopySegmentSafe false after) :
    CopySegmentSafe false (Discv5.EntrySet.X86_64.shiftEvents initial j n ++ after) := by
  induction n generalizing j with
  | zero => simpa [Discv5.EntrySet.X86_64.shiftEvents, Discv5.EntrySet.X86_64.shiftGateEvents,
      Discv5.EntrySet.X86_64.marked, CopySegmentSafe] using safe
  | succ n ih =>
    simp only [Discv5.EntrySet.X86_64.shiftEvents, Discv5.EntrySet.X86_64.shiftNextEvents,
      Discv5.EntrySet.X86_64.shiftGateEvents, Discv5.EntrySet.X86_64.shiftCopyEvents,
      List.append_assoc, Discv5.EntrySet.X86_64.marked]
    apply CopySegmentSafe.call_trace
    exact ih (j-1)

theorem finish_segment_safe (initial : Cpu) :
    CopySegmentSafe false (Discv5.EntrySet.X86_64.finishTrace initial) := by
  simp [Discv5.EntrySet.X86_64.finishTrace, Discv5.EntrySet.X86_64.restoreTrace,
    Discv5.EntrySet.X86_64.restoreEvent, Discv5.EntrySet.X86_64.marked, CopySegmentSafe]

theorem reserve_segment_safe (initial : Cpu) {after : List Discv5.EntrySet.X86_64.Event}
    (safe : CopySegmentSafe false after) :
    CopySegmentSafe false (Discv5.EntrySet.X86_64.reserveEvents initial ++ after) := by
  simp only [Discv5.EntrySet.X86_64.reserveEvents, List.append_assoc]
  split
  · simpa [Discv5.EntrySet.X86_64.marked, CopySegmentSafe] using safe
  · exact shift_segment_safe initial _ _ safe

theorem execution_segment_safe (initial : Cpu) :
    CopySegmentSafe false (Discv5.EntrySet.X86_64.executionEvents initial) := by
  let finish := finish_segment_safe initial
  let installed := install_segment_safe initial (Discv5.EntrySet.X86_64.selected initial) finish
  have counted : CopySegmentSafe false (Discv5.EntrySet.X86_64.countEvents initial ++
      Discv5.EntrySet.X86_64.installEvents initial (Discv5.EntrySet.X86_64.selected initial) ++
      Discv5.EntrySet.X86_64.finishTrace initial) := by
    simpa [Discv5.EntrySet.X86_64.countEvents, CopySegmentSafe, List.append_assoc] using installed
  unfold Discv5.EntrySet.X86_64.executionEvents
  split
  · unfold Discv5.EntrySet.X86_64.replaceEvents
    rw [List.append_assoc]
    exact CopySegmentSafe.caller_prefix (search_caller_only initial) installed
  · split
    · unfold Discv5.EntrySet.X86_64.insertionEvents
      repeat rw [List.append_assoc]
      exact CopySegmentSafe.caller_prefix (search_caller_only initial) (reserve_segment_safe initial counted)
    · unfold Discv5.EntrySet.X86_64.fullEvents
      rw [List.append_assoc]
      apply CopySegmentSafe.caller_prefix (search_caller_only initial)
      simpa [Discv5.EntrySet.X86_64.marked, CopySegmentSafe] using finish

theorem completed_copy_segment_single_return
    {g : Discv5.EntrySet.X86_64.Grants} {s t : Cpu}
    {events before after : List Discv5.EntrySet.X86_64.Event}
    {copied : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.EntrySet.X86_64.Entry g s)
    (done : Discv5.EntrySet.X86_64.Completed s t events)
    (splitTrace : events = before ++ copied.map Discv5.EntrySet.X86_64.Event.copy ++ after) :
    (copied.filter (fun e => e.width == 1)).length ≤ 1 := by
  have safe := execution_segment_safe s
  rw [← Discv5.EntrySet.X86_64.every_run_trace entry done, splitTrace, List.append_assoc] at safe
  obtain ⟨_, suffix⟩ := CopySegmentSafe.suffix safe
  exact CopySegmentSafe.segment suffix

theorem completed_copy_segment_prefix_rsp
    {g : Discv5.EntrySet.X86_64.Grants} {s t child mid : Cpu} {base stop : Val}
    {events before after : List Discv5.EntrySet.X86_64.Event}
    {copied pre rest : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.EntrySet.X86_64.Entry g s)
    (done : Discv5.EntrySet.X86_64.Completed s t events)
    (splitTrace : events = before ++ copied.map Discv5.EntrySet.X86_64.Event.copy ++ after)
    (segment : Discv5.Copy.X86_64.Retires base stop child pre mid)
    (splitCopy : copied = pre ++ rest) (clear : child.flags.df = false) :
    mid.regs.rsp = child.regs.rsp ∨ mid.regs.rsp = child.regs.rsp + 8#64 := by
  have count := completed_copy_segment_single_return entry done splitTrace
  rw [splitCopy, List.filter_append, List.length_append] at count
  exact copy_retires_at_most_one_ret segment clear (by omega)

theorem copy_nonreturn_next_pc {base : Val} {s : Cpu} {i : Instr}
    (live : s.ms = none) (clear : s.flags.df = false)
    (fetched : Discv5.Copy.X86_64.fetch base s = some i)
    (nonreturn : (Discv5.Copy.X86_64.observe s i).width ≠ 1) :
    (step i s).rip = s.rip ∨ (step i s).rip = s.rip + 2#64 ∨
      (step i s).rip = s.rip + 3#64 := by
  have member : i ∈ Discv5.Copy.X86_64.instructions := by
    unfold Discv5.Copy.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · exact Discv5.Copy.X86_64.decode_member fetched
    · contradiction
  simp only [Discv5.Copy.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simp [Discv5.Copy.X86_64.loadCounter,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,
      Regs.set,Cpu.writeOperand,Cpu.readOperand,wellFormed2,Operand.isMem,Cpu.halt]
  · by_cases zero : s.regs.rcx = 0
    · rw [Discv5.Copy.X86_64.iterationExit _ live zero]
      simp [Cpu.setRip]
    · rw [Discv5.Copy.X86_64.iteration _ live clear zero]
      simp [Cpu.setRip]
  · simp [Discv5.Copy.X86_64.setResult,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,
      Regs.set,Cpu.writeOperand,Cpu.readOperand,wellFormed2,Operand.isMem,Cpu.halt]
  · simp [Discv5.Copy.X86_64.observe,Discv5.Copy.X86_64.ret] at nonreturn

theorem copy_nonreturn_away {base stop : Val} {s : Cpu} {i : Instr}
    (live : s.ms = none) (clear : s.flags.df = false)
    (fetched : Discv5.Copy.X86_64.fetch base s = some i)
    (nonreturn : (Discv5.Copy.X86_64.observe s i).width ≠ 1)
    (far : 12 ≤ (stop - base).toNat) : (step i s).rip ≠ stop := by
  have offset : (s.rip - base).toNat < 9 := by
    unfold Discv5.Copy.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · simp [Discv5.Copy.X86_64.offsets] at *
      omega
    · contradiction
  have small : ∀ n : Nat, n ≤ 3 → ((s.rip + BitVec.ofNat 64 n) - base).toNat < 12 := by
    intro n hn
    have eq : (s.rip + BitVec.ofNat 64 n) - base = (s.rip - base) + BitVec.ofNat 64 n := by
      simp only [BitVec.sub_eq_add_neg]
      ac_rfl
    rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega : (s.rip - base).toNat + n < 2^64)]
    omega
  have next := copy_nonreturn_next_pc live clear fetched nonreturn
  intro same
  rcases next with next | next | next
  · have := small 0 (by decide)
    simp only [BitVec.add_zero] at this
    rw [same] at next
    rw [next] at far
    omega
  · have := small 2 (by decide)
    rw [same] at next
    rw [next] at far
    omega
  · have := small 3 (by decide)
    rw [same] at next
    rw [next] at far
    omega

theorem copy_no_return_stays_away {base stop : Val} {s t : Cpu}
    {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires base stop s events t)
    (clear : s.flags.df = false) (far : 12 ≤ (stop - base).toNat)
    (initialAway : s.rip ≠ stop) (noReturn : ∀ e ∈ events, e.width ≠ 1) : t.rip ≠ stop := by
  induction run with
  | done => exact initialAway
  | @next state final instr tail live away fetched rest ih =>
    have head := noReturn (Discv5.Copy.X86_64.observe state instr) (by simp)
    have following := copy_nonreturn_away live clear fetched head far
    have nextClear := (Discv5.Copy.X86_64.Retires.next live away fetched (.done _)).forward clear
    exact ih nextClear following (by intro e h; exact noReturn e (by simp [h]))

theorem completed_copy_segment_exactly_one
    {g : Discv5.EntrySet.X86_64.Grants} {s t child finish : Cpu}
    {events before after : List Discv5.EntrySet.X86_64.Event}
    {copied : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.EntrySet.X86_64.Entry g s)
    (done : Discv5.EntrySet.X86_64.Completed s t events)
    (splitTrace : events = before ++ copied.map Discv5.EntrySet.X86_64.Event.copy ++ after)
    (native : Discv5.Copy.X86_64.Completed child finish copied)
    (clear : child.flags.df = false)
    (far : 12 ≤ (Discv5.Copy.X86_64.continuation child - child.rip).toNat) :
    (copied.filter (fun e => e.width == 1)).length = 1 := by
  have count := completed_copy_segment_single_return entry done splitTrace
  have nonzero : (copied.filter (fun e => e.width == 1)).length ≠ 0 := by
    intro zero
    have noReturn : ∀ e ∈ copied, e.width ≠ 1 := by
      intro e member width
      have found : e ∈ copied.filter (fun e => e.width == 1) := by simp [member,width]
      have positive := List.length_pos_of_mem found
      omega
    have startAway : child.rip ≠ Discv5.Copy.X86_64.continuation child := by
      intro same
      rw [← same, BitVec.sub_self] at far
      contradiction
    have away := copy_no_return_stays_away native.1 clear far startAway noReturn
    exact away native.2
  omega

theorem copy_width_one_is_ret {base : Val} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch base s = some i)
    (width : (Discv5.Copy.X86_64.observe s i).width = 1) : i = Discv5.Copy.X86_64.ret := by
  unfold Discv5.Copy.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · have member := Discv5.Copy.X86_64.decode_member fetched
    simp only [Discv5.Copy.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;>
      simp_all [Discv5.Copy.X86_64.observe,Discv5.Copy.X86_64.loadCounter,
        Discv5.Copy.X86_64.copyBytes,Discv5.Copy.X86_64.setResult,Discv5.Copy.X86_64.ret]
    split at width <;> simp_all
  · contradiction

theorem copy_ret_step_rsp {s : Cpu} (live : s.ms = none)
    (nextLive : (step Discv5.Copy.X86_64.ret s).ms = none) :
    (step Discv5.Copy.X86_64.ret s).regs.rsp = s.regs.rsp + 8#64 := by
  simp [Discv5.Copy.X86_64.ret,step,Cpu.stopped,live,Cpu.popValue,Cpu.setRipChecked,
    Cpu.setReg,Regs.set,Cpu.halt,Regs.get] at nextLive ⊢
  split at nextLive <;> simp_all [Cpu.halt,Regs.get]

theorem copy_one_return_rsp {base stop : Val} {s t : Cpu}
    {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires base stop s events t)
    (clear : s.flags.df = false) (finalLive : t.ms = none)
    (count : (events.filter (fun e => e.width == 1)).length = 1) :
    t.regs.rsp = s.regs.rsp + 8#64 := by
  induction run with
  | done => simp at count
  | @next state final instr tail live away fetched rest ih =>
    have nextClear := (Discv5.Copy.X86_64.Retires.next live away fetched (.done _)).forward clear
    have nextLive : (step instr state).ms = none := by cases rest with
      | done => exact finalLive
      | next live _ _ _ => exact live
    by_cases head : (Discv5.Copy.X86_64.observe state instr).width = 1
    · have emptyList : tail.filter (fun e => e.width == 1) = [] := by simpa [head] using count
      have empty : (tail.filter (fun e => e.width == 1)).length = 0 := by simp [emptyList]
      have noTail : ∀ e ∈ tail, e.width ≠ 1 := by
        intro e member width
        have found : e ∈ tail.filter (fun e => e.width == 1) := by simp [member,width]
        have positive := List.length_pos_of_mem found
        omega
      have tailSP := copy_retires_no_ret rest nextClear noTail
      have isRet := copy_width_one_is_ret fetched head
      subst instr
      exact tailSP.trans (copy_ret_step_rsp live nextLive)
    · have tailCount : (tail.filter (fun e => e.width == 1)).length = 1 := by simpa [head] using count
      have stepSP : (step instr state).regs.rsp = state.regs.rsp := by
        rcases copy_step_rsp live clear fetched with unchanged | ⟨ret,changed⟩
        · exact unchanged
        · subst instr
          simp [Discv5.Copy.X86_64.observe,Discv5.Copy.X86_64.ret] at head
      exact (ih nextClear finalLive tailCount).trans (congrArg (fun x => x + 8#64) stepSP)

theorem linked_copy_return_far {base : Val} {s : Cpu} {i : Discv5.EntrySet.X86_64.Site}
    (site : Discv5.EntrySet.X86_64.CopySite i)
    (pc : s.rip = Discv5.EntrySet.X86_64.copyTarget base)
    (link : Discv5.Copy.X86_64.continuation s = Discv5.EntrySet.X86_64.sitePC base i + 5#64) :
    12 ≤ (Discv5.Copy.X86_64.continuation s - s.rip).toNat := by
  rw [link, pc]
  rcases site with rfl | rfl | rfl
  · change 12 ≤ ((base + 175#64 + 5#64) - (base - 5232#64)).toNat
    have eq : (base + 175#64 + 5#64) - (base - 5232#64) = 5412#64 := by
      have target : base + 175#64 + 5#64 = (base - 5232#64) + 5412#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      rw [target, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [eq]; decide
  · change 12 ≤ ((base + 236#64 + 5#64) - (base - 5232#64)).toNat
    have eq : (base + 236#64 + 5#64) - (base - 5232#64) = 5473#64 := by
      have target : base + 236#64 + 5#64 = (base - 5232#64) + 5473#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      rw [target, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [eq]; decide
  · change 12 ≤ ((base + 256#64 + 5#64) - (base - 5232#64)).toNat
    have eq : (base + 256#64 + 5#64) - (base - 5232#64) = 5493#64 := by
      have target : base + 256#64 + 5#64 = (base - 5232#64) + 5493#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      rw [target, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [eq]; decide

theorem linked_copy_restores {g : Discv5.EntrySet.X86_64.Grants}
    {s t child finish : Cpu} {base : Val} {i : Discv5.EntrySet.X86_64.Site}
    {events before after : List Discv5.EntrySet.X86_64.Event}
    {copied : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.EntrySet.X86_64.Entry g s)
    (done : Discv5.EntrySet.X86_64.Completed s t events)
    (splitTrace : events = before ++ copied.map Discv5.EntrySet.X86_64.Event.copy ++ after)
    (site : Discv5.EntrySet.X86_64.CopySite i)
    (pc : child.rip = Discv5.EntrySet.X86_64.copyTarget base)
    (link : Discv5.Copy.X86_64.continuation child = Discv5.EntrySet.X86_64.sitePC base i + 5#64)
    (native : Discv5.Copy.X86_64.Completed child finish copied)
    (clear : child.flags.df = false) (finalLive : finish.ms = none) :
    finish.regs.rsp = child.regs.rsp + 8#64 := by
  have far := linked_copy_return_far site pc link
  have count := completed_copy_segment_exactly_one entry done splitTrace native clear far
  exact copy_one_return_rsp native.1 clear finalLive count

theorem linked_copy_resume {g : Discv5.EntrySet.X86_64.Grants}
    {s t child finish : Cpu} {i : Discv5.EntrySet.X86_64.Site}
    {events before after : List Discv5.EntrySet.X86_64.Event}
    {copied : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.EntrySet.X86_64.Entry g s)
    (done : Discv5.EntrySet.X86_64.Completed s t events)
    (splitTrace : events = before ++ copied.map Discv5.EntrySet.X86_64.Event.copy ++ after)
    (site : Discv5.EntrySet.X86_64.CopySite i)
    (pc : child.rip = Discv5.EntrySet.X86_64.copyTarget s.rip)
    (link : Discv5.Copy.X86_64.continuation child = Discv5.EntrySet.X86_64.sitePC s.rip i + 5#64)
    (native : Discv5.Copy.X86_64.Completed child finish copied)
    (clear : child.flags.df = false) (finalLive : finish.ms = none)
    (childSP : child.regs.rsp = s.regs.rsp - 80#64) :
    ∃ j : EntrySite, finish.rip = entrySitePC s.rip j ∧
      finish.regs.rsp = s.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have restored := linked_copy_restores entry done splitTrace site pc link native clear finalLive
  rcases site with rfl | rfl | rfl
  · refine ⟨51, ?_, ?_⟩
    · rw [native.2,link]; change s.rip + 175#64 + 5#64 = s.rip + 180#64
      rw [BitVec.add_assoc]; rfl
    · rw [restored,childSP]; change (s.regs.rsp - 80#64) + 8#64 = s.regs.rsp - 72#64; bv_decide
  · refine ⟨65, ?_, ?_⟩
    · rw [native.2,link]; change s.rip + 236#64 + 5#64 = s.rip + 241#64
      rw [BitVec.add_assoc]; rfl
    · rw [restored,childSP]; change (s.regs.rsp - 80#64) + 8#64 = s.regs.rsp - 72#64; bv_decide
  · refine ⟨70, ?_, ?_⟩
    · rw [native.2,link]; change s.rip + 256#64 + 5#64 = s.rip + 261#64
      rw [BitVec.add_assoc]; rfl
    · rw [restored,childSP]; change (s.regs.rsp - 80#64) + 8#64 = s.regs.rsp - 72#64; bv_decide

end Discv5.SetEndpoint.X86_64
