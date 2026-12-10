import Proofs.Discv5ShellSendX86_64LinuxDeterminism

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr.X86_64 (shift_span)
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 4000
set_option maxHeartbeats 3500000

def fetch_grant {g : Grants} {table socket action s} (entry : Entry g table socket action s)
    (off bytes : Nat) (fit : off + bytes ≤ 160) :
    Executable g (text s.rip) (s.rip + BitVec.ofNat 64 off) bytes := by
  intro j within
  have owned := shift_span (r := text s.rip) entry.codeValid fit j within
  exact ⟨owned, entry.codeGrant _ (.inl owned)⟩

theorem grant_plain {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (off bytes : Nat) (fit : off + bytes ≤ 160) :
    Granted g s table socket action (ordinaryAt s off bytes) := by
  refine ⟨fetch_grant e off bytes fit, ?_, ?_⟩
  all_goals intro _ _ impossible; cases impossible

theorem grant_read {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (off bytes : Nat) (fit : off + bytes ≤ 160)
    (p : Val) (span : ∀ j < 8, reads s action (p + BitVec.ofNat 64 j)) :
    Granted g s table socket action (ordinaryAt s off bytes (some (p,8))) := by
  refine ⟨fetch_grant e off bytes fit, ?_, ?_⟩
  · intro a n h j inside
    cases h
    have owned := span j inside
    exact ⟨owned, e.readGrant _ owned⟩
  · intro _ _ impossible; cases impossible

theorem grant_write {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (off bytes : Nat) (fit : off + bytes ≤ 160)
    (p : Val) (span : ∀ j < 8, writes s (p + BitVec.ofNat 64 j)) :
    Granted g s table socket action (ordinaryAt s off bytes none (some (p,8))) := by
  refine ⟨fetch_grant e off bytes fit, ?_, ?_⟩
  · intro _ _ impossible; cases impossible
  · intro a n h j inside
    cases h
    have owned := span j inside
    exact ⟨owned, e.writeGrant _ owned⟩

theorem grant_return {g : Grants} {table socket action s} (e : Entry g table socket action s) :
    Granted g s table socket action (ordinaryAt s 159 1 (some (s.regs.rsp, 8))) := by
  apply grant_read e 159 1 (by decide)
  intro i byte
  exact .inr (.inl (Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) byte))

theorem grant_context {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (off instr contextOff : Nat) (fit : off + instr ≤ 160) (inside : contextOff + 8 ≤ 64) :
    Granted g s table socket action (ordinaryAt s off instr
      (some (s.regs.rdi + BitVec.ofNat 64 contextOff, 8))) := by
  apply grant_read e off instr fit
  intro i byte
  exact .inr (.inr (.inl (shift_span (r := context s) (e.regionsValid _ (by simp)) inside i byte)))

theorem grant_action {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (off instr actionOff : Nat) (fit : off + instr ≤ 160) (inside : actionOff + 8 ≤ (actionRegion s action).size) :
    Granted g s table socket action (ordinaryAt s off instr
      (some (s.regs.rsi + BitVec.ofNat 64 actionOff, 8))) := by
  apply grant_read e off instr fit
  intro i byte
  have base : (actionRegion s action).base = s.regs.rsi := by cases action <;> rfl
  refine .inr (.inr (.inr ?_))
  simpa only [base] using shift_span (r := actionRegion s action) (e.regionsValid _ (by simp)) inside i byte

theorem grant_event {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (off instr eventOff : Nat) (fit : off + instr ≤ 160) (inside : eventOff + 8 ≤ 24) :
    Granted g s table socket action (ordinaryAt s off instr none
      (some (s.regs.rdx + BitVec.ofNat 64 eventOff, 8))) := by
  apply grant_write e off instr fit
  intro i byte
  exact .inr (shift_span (r := eventRegion s) (e.regionsValid _ (by simp)) inside i byte)

theorem grant_stack_write {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (off instr n : Nat) (fit : off + instr ≤ 160) (positive : 0 < n) (bound : n ≤ 24) :
    Granted g s table socket action (ordinaryAt s off instr none (some (spillAddress s n, 8))) := by
  apply grant_write e off instr fit
  intro i byte
  exact .inl (spill_span e positive bound byte)

theorem grant_stack_read {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (off instr n : Nat) (fit : off + instr ≤ 160) (positive : 0 < n) (bound : n ≤ 24) :
    Granted g s table socket action (ordinaryAt s off instr (some (spillAddress s n, 8))) := by
  apply grant_read e off instr fit
  intro i byte
  exact .inl (spill_span e positive bound byte)

theorem grant_pushTrace {g : Grants} {table socket act s} (e : Entry g table socket act s)
    (n : Nat) (fit : n ≤ 6) (o : Observation) (member : o ∈ pushTrace s n) :
    Granted g s table socket act o := by
  induction n with
  | zero => cases member
  | succ n ih =>
    rcases List.mem_append.mp member with early | newest
    · exact ih (by omega) early
    · obtain rfl := List.mem_singleton.mp newest
      change Granted g s table socket act (ordinaryAt s linuxOffsets[n]!
        (if n < 2 then 1 else 2) none (some (spillAddress s (n+1), 8)))
      apply grant_stack_write e _ _ _ _ (by omega) (by omega)
      have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem grant_head {g : Grants} {table socket act s} (e : Entry g table socket act s)
    (o : Observation) (member : o ∈ headTrace s) : Granted g s table socket act o := by
  simp only [headTrace, List.mem_append, moveTrace, eventTrace, dispatchTrace,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
  rcases member with push | alloc | a | b | c | event0 | event1 | event2 | error | tag | jump
  · exact grant_pushTrace e 6 (by decide) _ push
  · subst o
    exact grant_plain e 10 7 (by decide)
  · subst o
    exact grant_plain e 17 3 (by decide)
  · subst o
    exact grant_plain e 20 3 (by decide)
  · subst o
    exact grant_plain e 23 3 (by decide)
  · subst o
    exact grant_event e 26 8 0 (by decide) (by decide)
  · subst o
    exact grant_event e 34 9 8 (by decide) (by decide)
  · subst o
    exact grant_event e 43 9 16 (by decide) (by decide)
  · subst o
    exact grant_plain e 52 6 (by decide)
  · subst o
    exact grant_action e 58 5 8 (by decide) (by cases act <;> simp [actionRegion] <;> omega)
  · subst o
    exact grant_plain e 63 2 (by decide)

theorem grant_tail {g : Grants} {table socket act s} (e : Entry g table socket act s)
    (o : Observation) (member : o ∈ tailTrace s) : Granted g s table socket act o := by
  simp only [tailTrace, afterStatusTrace, plain, List.map_cons, List.map_nil, returnTrace,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
  rcases member with rfl | rfl | inPops | rfl
  · exact grant_plain e 140 2 (by decide)
  · exact grant_plain e 142 7 (by decide)
  · obtain ⟨k, kRange, rfl⟩ := List.mem_map.mp inPops
    have bound := List.mem_range.mp kRange
    apply grant_stack_read e _ _ _ _ (by omega) (by omega)
    have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact grant_return e

theorem grant_local {g : Grants} {table socket act s} (e : Entry g table socket act s)
    (o : Observation) (member : o ∈ localTrace s) : Granted g s table socket act o := by
  rcases List.mem_append.mp member with store | tail
  · obtain rfl := List.mem_singleton.mp store
    exact grant_event e 135 5 16 (by decide) (by decide)
  · exact grant_tail e o tail

theorem grant_child {g : Grants} {table socket endpoint payload s v events}
    (e : Entry g table socket (.send endpoint payload) s)
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81)
      (childEntry s) events v)
    (o : Access) (member : o ∈ events) :
    Granted g s table socket (.send endpoint payload) (.child o) := by
  have checks := sockaddr_checks e
  rw [← child_continuation] at run
  have grant := (X86_64.Linux.discv5_shell_sockaddr.equal.memorySafety g (childEntry s) v events
    checks run).1 o member
  obtain ⟨_, _, stack, out, _⟩ := child_stack_extents e
  obtain ⟨_, source⟩ := child_input_extent e
  refine ⟨grant.1, ?_, ?_⟩
  · intro a n eq i fit
    obtain ⟨access, readable, canonical⟩ := grant.2.1 a n eq i fit
    refine ⟨?_, readable, canonical⟩
    rcases access with input | ret
    · exact .inr (.inr (.inr (source _ input)))
    · exact .inl (stack _ ret)
  · intro a n eq i fit
    obtain ⟨access, writable, canonical⟩ := grant.2.2 a n eq i fit
    exact ⟨.inl (out _ access), writable, canonical⟩

theorem grant_child_path {g : Grants} {table socket endpoint payload s v events}
    (e : Entry g table socket (.send endpoint payload) s)
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81)
      (childEntry s) events v)
    (o : Observation) (member : o ∈ childTracePrefix s events) :
    Granted g s table socket (.send endpoint payload) o := by
  simp only [childTracePrefix, callTrace, destinationTrace, plain, List.map_cons, List.map_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
  rcases member with head | rfl | rfl | rfl | rfl | child | rfl | rfl | rfl
  · exact grant_head e o head
  · exact grant_plain e 65 4 (by decide)
  · exact grant_context e 69 4 8 (by decide) (by decide)
  · exact grant_plain e 73 3 (by decide)
  · exact grant_stack_write e 76 5 24 (by decide) (by decide) (by decide)
  · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp child
    exact grant_child e run a inside
  · exact grant_plain e 81 6 (by decide)
  · exact grant_plain e 87 3 (by decide)
  · exact grant_plain e 90 2 (by decide)

theorem grant_syscall {g : Grants} {table socket endpoint payload s}
    (e : Entry g table socket (.send endpoint payload) s)
    (addressLen : Nat) (supported : addressLen = 16 ∨ addressLen = 28) :
    Granted g s table socket (.send endpoint payload) (syscallTrace s socket payload.length addressLen) := by
  have bound := e.checkedAction.2
  have lenEq : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have addrEq : (BitVec.ofNat 64 addressLen).toNat = addressLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have lengthPass : BitVec.ofNat 64 addressLen = 16#64 ∨ BitVec.ofNat 64 addressLen = 28#64 := by
    rcases supported with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨fetch_grant e 117 2 (by decide), rfl, rfl, rfl, e.owns, rfl, rfl, lengthPass, ?_, ?_⟩
  · intro i fit
    change i < (BitVec.ofNat 64 payload.length).toNat at fit
    rw [lenEq] at fit
    have inside := shift_span (r := actionRegion s (.send endpoint payload))
      (e.regionsValid _ (by simp)) (off := 56) (width := payload.length) (Nat.le_refl _) i fit
    exact ⟨inside, e.readGrant _ (.inr (.inr (.inr inside)))⟩
  · intro i fit
    change i < (BitVec.ofNat 64 addressLen).toNat at fit
    rw [addrEq] at fit
    have inside := stack_span e (n := 184) (off := 0) (i := i) (by decide) (by omega)
    have same : (frame s.regs.rsp).Contains (sockaddrAddress s + BitVec.ofNat 64 i) := by
      simpa only [BitVec.add_zero] using inside
    exact ⟨same, e.readGrant _ (.inl same)⟩

theorem grant_issued {g : Grants} {table socket endpoint payload s}
    (e : Entry g table socket (.send endpoint payload) s) (c : SendCompletion) {addrLen : Nat}
    (supported : addrLen = 16 ∨ addrLen = 28) (o : Observation)
    (member : o ∈ issuedTrace s socket payload.length addrLen c.reply) :
    Granted g s table socket (.send endpoint payload) o := by
  simp only [issuedTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
  rcases member with setup | rfl | reply
  · obtain ⟨k, range, inSetup⟩ := List.mem_flatMap.mp setup
    have bound := List.mem_range.mp range
    have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals obtain rfl := List.mem_singleton.mp inSetup
    · exact grant_plain e 92 3 (by decide)
    · have read := grant_context e 95 3 0 (by decide) (by decide)
      simpa [syscallSetupTrace] using read
    · exact grant_plain e 98 4 (by decide)
    · exact grant_action e 102 4 48 (by decide) (by simp [actionRegion])
    · exact grant_plain e 106 3 (by decide)
    · exact grant_plain e 109 3 (by decide)
    · exact grant_plain e 112 5 (by decide)
  · exact grant_syscall e _ supported
  · generalize c.reply = replyValue at reply
    cases replyValue
    · simp only [nativeReplyTrace, replyCheckTrace, replySuccessTrace, plain, List.map_cons, List.map_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at reply
      rcases reply with rfl | rfl | rfl | tail
      · exact grant_plain e 119 6 (by decide)
      · exact grant_plain e 125 2 (by decide)
      · exact grant_plain e 127 2 (by decide)
      · exact grant_tail e o tail
    · simp only [nativeReplyTrace, replyCheckTrace, replyErrorTrace, storeErrorTrace,
        plain, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at reply
      rcases reply with rfl | rfl | rfl | rfl | rfl | tail
      · exact grant_plain e 119 6 (by decide)
      · exact grant_plain e 125 2 (by decide)
      · exact grant_plain e 129 3 (by decide)
      · exact grant_plain e 132 3 (by decide)
      · exact grant_event e 135 5 16 (by decide) (by decide)
      · exact grant_tail e o tail

theorem grants_of_form {g : Grants} {table socket action s c trace}
    (e : Entry g table socket action s) (form : TraceForm s socket action c trace) :
    ∀ obs ∈ trace, Granted g s table socket action obs := by
  intro o member
  cases action with
  | other kind =>
    change trace = headTrace s ++ localTrace s at form
    rw [form] at member
    rcases List.mem_append.mp member with head | tail
    · exact grant_head e o head
    · exact grant_local e o tail
  | send endpoint payload =>
    obtain ⟨v, childEvents, run, eq⟩ := form
    rw [eq] at member
    rcases List.mem_append.mp member with caller | tail
    · exact grant_child_path e run o caller
    · by_cases notSent : (datagramLayout socket endpoint).length = 0
      · simp only [notSent, if_true] at tail
        exact grant_local e o tail
      · simp only [notSent, if_false] at tail
        have support := (sockaddr_length_cases socket endpoint).resolve_left notSent
        exact grant_issued e c support o tail

end Discv5.ShellSend.X86_64.Linux
