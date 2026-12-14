import Proofs.Discv5ShellSendX86_64WindowsContract

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr.X86_64 (shift_span)
open Discv5.Bucket.X86_64 (offset_in spillAddress)
open Discv5.ShellSend.X86_64.Linux (returnSlot actionRegion context eventRegion)

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

def ReadableAt (_api : APIs) (s : Cpu) (act : Action) (a : Val) : Prop :=
  ∃ r ∈ inputRegions s act ++ [frame s.regs.rsp], Region.Contains r a

def BytesGranted (owned permitted : Val → Prop) (p : Val) (width : Nat) : Prop :=
  ∀ i < width, let a := p + BitVec.ofNat 64 i; owned a ∧ permitted a ∧ canonical a = true

def ReturnStack (g : Grants) (s : Cpu) (stack : Val) : Prop :=
  BytesGranted (frame s.regs.rsp).Contains g.readable stack 8

def CodeAt (s : Cpu) (a : Val) : Prop := ∃ r ∈ textRegions s.rip, Region.Contains r a

def NativeStack (g : Grants) (s : Cpu) (stack : Val) (home : List Nat) : Prop :=
  ReturnStack g s stack ∧ stack.toNat % 16 = 8 ∧
  BytesGranted (frame s.regs.rsp).Contains g.writable (stack + 8) 32 ∧
  ∀ i ∈ home, i < 32

def Granted (api : APIs) (g : Grants) (table : DescriptorTable) (socket : Socket)
    (s : Cpu) (act : Action) : Observation → Prop
  | .ordinary o =>
    BytesGranted (CodeAt s) g.executable o.pc o.width ∧
      (∀ p n, o.read = some (p, n) → BytesGranted (ReadableAt api s act) g.readable p n) ∧
      (∀ p n, o.write = some (p, n) → BytesGranted (mayWrite api s) g.writable p n)
  | .child o =>
    BytesGranted (childCode s.rip).Contains g.executable o.pc o.width ∧
      (∀ p n, o.read = some (p, n) → BytesGranted (ReadableAt api s act) g.readable p n) ∧
      (∀ p n, o.write = some (p, n) → BytesGranted (mayWrite api s) g.writable p n)
  | .send pc args stack home =>
    pc = api.sendto ∧ g.executable pc ∧ canonical pc = true ∧ Owns table socket ∧
      args.descriptor = socket.descriptor.toBitVec ∧ args.flags = 0 ∧
      BytesGranted (actionRegion s act).Contains g.readable args.payload args.size.toNat ∧
      BytesGranted (frame s.regs.rsp).Contains g.readable args.destination args.destinationSize.toNat ∧
      NativeStack g s stack home ∧
      BytesGranted (frame s.regs.rsp).Contains g.readable (stack + 40) 12
  | .error pc stack home =>
    pc = api.lastError ∧ g.executable pc ∧ canonical pc = true ∧ NativeStack g s stack home

private theorem owned_read {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (a : Val) (owns : ReadableAt api s act a) : g.readable a ∧ canonical a = true := by
  obtain ⟨r, listed, inside⟩ := owns
  exact e.readGrant r listed a inside

private theorem grant_fetch {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (off width : Nat) (fit : off + width ≤ 166) :
    BytesGranted (CodeAt s) g.executable (s.rip + BitVec.ofNat 64 off) width := by
  intro i within
  have checked := e.textValid _ (by simp [textRegions] : wrapperCode s.rip ∈ _)
  have span := shift_span (r := wrapperCode s.rip) checked (wrapper_complete.2.1.symm ▸ fit) i within
  exact ⟨⟨_, by simp [textRegions], span⟩, e.codeGrant _ (by simp [textRegions]) _ span⟩

private theorem grant_plain {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (off width : Nat) (fit : off + width ≤ 166) :
    Granted api g table socket s act (ordinaryAt s off width) := by
  refine ⟨grant_fetch e off width fit, ?_, ?_⟩
  all_goals intro _ _ impossible; cases impossible

private theorem grant_read {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (off width : Nat) (fit : off + width ≤ 166) (p : Val) (n : Nat)
    (span : ∀ i < n, ReadableAt api s act (p + BitVec.ofNat 64 i)) :
    Granted api g table socket s act (ordinaryAt s off width (some (p, n))) := by
  refine ⟨grant_fetch e off width fit, ?_, ?_⟩
  · intro a w equality i inside
    cases equality
    exact ⟨span i inside, owned_read e _ (span i inside)⟩
  · intro _ _ impossible; cases impossible

private theorem grant_write {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (off width : Nat) (fit : off + width ≤ 166) (p : Val)
    (span : ∀ i < 8, mayWrite api s (p + BitVec.ofNat 64 i)) :
    Granted api g table socket s act (ordinaryAt s off width none (some (p, 8))) := by
  refine ⟨grant_fetch e off width fit, ?_, ?_⟩
  · intro _ _ impossible; cases impossible
  · intro a n equality i inside
    cases equality
    exact ⟨span i inside, e.writeGrant _ (span i inside)⟩

private theorem grant_event {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (off width eventOff : Nat) (fit : off + width ≤ 166) (inside : eventOff + 8 ≤ 24) :
    Granted api g table socket s act (ordinaryAt s off width none
      (some (s.regs.rdx + BitVec.ofNat 64 eventOff, 8))) := by
  apply grant_write e off width fit
  intro i byte
  exact .inr (shift_span (r := eventRegion s)
    (e.dataValid _ (by simp [writableRegions])) inside i byte)

private theorem grant_action {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (off width actionOff : Nat) (fit : off + width ≤ 166) (inside : actionOff + 8 ≤ (actionRegion s act).size) :
    Granted api g table socket s act (ordinaryAt s off width
      (some (s.regs.rsi + BitVec.ofNat 64 actionOff, 8))) := by
  apply grant_read e off width fit
  intro i byte
  have base : (actionRegion s act).base = s.regs.rsi := by cases act <;> rfl
  refine ⟨actionRegion s act, by simp [inputRegions], ?_⟩
  simpa only [base] using shift_span (r := actionRegion s act)
    (e.dataValid _ (by simp [inputRegions])) inside i byte

private theorem grant_context {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (off width contextOff : Nat) (fit : off + width ≤ 166) (inside : contextOff + 8 ≤ 64) :
    Granted api g table socket s act (ordinaryAt s off width
      (some (s.regs.rdi + BitVec.ofNat 64 contextOff, 8))) := by
  apply grant_read e off width fit
  intro i byte
  exact ⟨context s, by simp [inputRegions],
    shift_span (r := context s) (e.dataValid _ (by simp [inputRegions])) inside i byte⟩

private theorem grant_stack_write {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (off width n : Nat) (fit : off + width ≤ 166) (positive : 0 < n) (bound : n ≤ 30) :
    Granted api g table socket s act (ordinaryAt s off width none (some (spillAddress s n, 8))) := by
  apply grant_write e off width fit
  intro i byte
  exact .inl (spill_span e positive bound byte)

private theorem grant_stack_read {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (off width n : Nat) (fit : off + width ≤ 166) (positive : 0 < n) (bound : n ≤ 30) :
    Granted api g table socket s act (ordinaryAt s off width (some (spillAddress s n, 8))) := by
  apply grant_read e off width fit
  intro i byte
  exact ⟨frame s.regs.rsp, by simp, spill_span e positive bound byte⟩

private theorem grant_push {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (n : Nat) (fit : n ≤ 6) (o : Observation) (member : o ∈ pushTrace s n) :
    Granted api g table socket s act o := by
  induction n with
  | zero => cases member
  | succ n ih =>
    rcases List.mem_append.mp member with previous | newest
    · exact ih (by omega) previous
    · obtain rfl := List.mem_singleton.mp newest
      apply grant_stack_write e _ _ _ _ (by omega) (by omega)
      have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem grant_pop {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (n : Nat) (fit : n ≤ 6) (o : Observation) (member : o ∈ popTrace s n) :
    Granted api g table socket s act o := by
  induction n with
  | zero => cases member
  | succ n ih =>
    rcases List.mem_append.mp member with previous | newest
    · exact ih (by omega) previous
    · obtain rfl := List.mem_singleton.mp newest
      apply grant_stack_read e _ _ _ _ (by omega) (by omega)
      have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem grant_head {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (o : Observation) (member : o ∈ headTrace s ++ dispatchTrace s) :
    Granted api g table socket s act o := by
  simp only [headTrace, dispatchTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc] at member
  rcases member with push | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grant_push e 6 (by decide) _ push
  · exact grant_plain e 10 7 (by decide)
  · exact grant_plain e 17 3 (by decide)
  · exact grant_plain e 20 3 (by decide)
  · exact grant_plain e 23 3 (by decide)
  · exact grant_event e 26 8 0 (by decide) (by decide)
  · exact grant_event e 34 9 8 (by decide) (by decide)
  · exact grant_event e 43 9 16 (by decide) (by decide)
  · exact grant_plain e 52 6 (by decide)
  · exact grant_action e 58 5 8 (by decide) (by cases act <;> simp [actionRegion] <;> omega)
  · exact grant_plain e 63 2 (by decide)

private theorem grant_tail {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (o : Observation) (member : o ∈ returnTailTrace s) :
    Granted api g table socket s act o := by
  simp only [returnTailTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc] at member
  rcases member with rfl | rfl | pops | rfl
  · exact grant_plain e 146 2 (by decide)
  · exact grant_plain e 148 7 (by decide)
  · exact grant_pop e 6 (by decide) _ pops
  · apply grant_read e 165 1 (by decide)
    intro i within
    exact ⟨returnSlot s.regs.rsp, by simp [inputRegions], offset_in (e.dataValid _ (by simp [inputRegions])) within⟩

private theorem grant_store {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (o : Observation) (member : o ∈ storeTrace s) : Granted api g table socket s act o := by
  obtain rfl := List.mem_singleton.mp member
  exact grant_event e 141 5 16 (by decide) (by decide)

private theorem grant_child {api g table socket s endpoint payload}
    (e : ScopedEntry api g table socket (.send endpoint payload) s)
    (o : Access) (member : o ∈ Discv5.ShellSockaddr.X86_64.nativeTrace .windows (childEntry s)) :
    Granted api g table socket s (.send endpoint payload) (.child o) := by
  have checks := sockaddr_checks e (child_frame e) rfl e.live child_stack child_input rfl
    (child_continuation s) (child_formation e)
  have grant := Discv5.ShellSockaddr.X86_64.grant_trace checks o member
  obtain ⟨_, _, stack, out, _⟩ := child_stack_geometry e child_stack (u := childEntry s) rfl
  obtain ⟨_, source⟩ := child_input_geometry e child_input (u := childEntry s)
  refine ⟨grant.1, ?_, ?_⟩
  · intro a n eq i fit
    obtain ⟨access, readable, canon⟩ := grant.2.1 a n eq i fit
    refine ⟨?_, readable, canon⟩
    rcases access with input | ret
    · exact ⟨actionRegion s (.send endpoint payload), by simp [inputRegions], source _ input⟩
    · exact ⟨frame s.regs.rsp, by simp, stack _ ret⟩
  · intro a n eq i fit
    obtain ⟨access, writable, canon⟩ := grant.2.2 a n eq i fit
    exact ⟨.inl (out _ access), writable, canon⟩

private theorem grant_destination {api g table socket s endpoint payload}
    (e : ScopedEntry api g table socket (.send endpoint payload) s)
    (o : Observation) (member : o ∈ destinationTrace s) :
    Granted api g table socket s (.send endpoint payload) o := by
  have paths := List.mem_append.mp (show o ∈ _ ++ routeTrace s from member)
  rcases paths with before | routed
  · rcases List.mem_append.mp before with caller | child
    · rcases List.mem_append.mp caller with head | setup
      · exact grant_head e o head
      · simp only [childSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
        rcases setup with rfl | rfl | rfl | rfl
        · exact grant_plain e 65 4 (by decide)
        · exact grant_context e 69 4 8 (by decide) (by decide)
        · exact grant_plain e 73 5 (by decide)
        · exact grant_stack_write e 78 5 30 (by decide) (by decide) (by decide)
    · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp child
      exact grant_child e a inside
  · simp only [routeTrace, List.mem_cons, List.not_mem_nil, or_false] at routed
    rcases routed with rfl | rfl | rfl
    · exact grant_plain e 83 6 (by decide)
    · exact grant_plain e 89 3 (by decide)
    · exact grant_plain e 92 2 (by decide)

private theorem stack_bytes {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (c : Volatile) :
    NativeStack g s (s.regs.rsp - 240) (c.homeWrites.map fun w => w.1.val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have inside := spill_span e (n := 30) (by decide) (by decide) hi
    exact ⟨inside, e.readGrant _ (by simp) _ inside⟩
  · rw [BitVec.toNat_sub_of_le e.stackRoom]
    have room := e.stackRoom
    have alignment := e.stackAligned
    change (s.regs.rsp.toNat - 240) % 16 = 8
    omega
  · intro i hi
    have inside := stack_span e (n := 240) (off := 8) (i := i) (by decide) (by omega)
    exact ⟨inside, e.writeGrant _ (.inl inside)⟩
  · intro i h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact v.1.isLt

private theorem grant_import {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (name : Import) (o : Observation) (member : o ∈ importTrace s name) :
    Granted api g table socket s act o := by
  simp only [importTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact grant_stack_write e (callOffset name) 5 30 (by cases name <;> decide) (by decide) (by decide)
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have listed : thunkCode s.rip name ∈ textRegions s.rip := by cases name <;> simp [textRegions]
      have inside := offset_in (r := thunkCode s.rip name) (e.textValid _ listed) hi
      exact ⟨⟨_, listed, inside⟩, e.codeGrant _ listed _ inside⟩
    · intro a n eq i hi
      cases eq
      have listed : importSlot s.rip name ∈ inputRegions s act := by cases name <;> simp [inputRegions]
      have inside := offset_in (e.dataValid _ (List.mem_append_left _ listed)) hi
      exact ⟨⟨_, List.mem_append_left _ listed, inside⟩, e.readGrant _ (List.mem_append_left _ listed) _ inside⟩
    · intro a n eq; cases eq

private theorem grant_setup_args {api g table socket s endpoint payload}
    (e : ScopedEntry api g table socket (.send endpoint payload) s)
    (o : Observation) (member : o ∈ argumentTrace s) :
    Granted api g table socket s (.send endpoint payload) o := by
  change o ∈ [argumentObservation s 0, argumentObservation s 1, argumentObservation s 2,
    argumentObservation s 3, argumentObservation s 4, argumentObservation s 5, argumentObservation s 6] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply grant_write e 94 5 (by decide)
    intro i hi
    exact .inl (stack_span e (n := 232) (off := 40) (i := i) (by decide) (by omega))
  · exact grant_plain e 99 5 (by decide)
  · apply grant_write e 104 5 (by decide)
    intro i hi
    exact .inl (stack_span e (n := 232) (off := 32) (i := i) (by decide) (by omega))
  · have read := grant_context e 109 3 0 (by decide) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at read
    exact read
  · exact grant_plain e 112 4 (by decide)
  · apply grant_read e 116 4 (by decide)
    intro i hi
    let r := actionRegion s (.send endpoint payload)
    exact ⟨r, by simp [r, inputRegions],
      shift_span (r := r) (e.dataValid _ (by simp [r, inputRegions])) (off := 48) (width := 4)
        (by change 52 ≤ 56 + payload.length; omega) i hi⟩
  · exact grant_plain e 120 3 (by decide)

private theorem granted_send {api g table socket s endpoint payload}
    (e : ScopedEntry api g table socket (.send endpoint payload) s) :
    Granted api g table socket s (.send endpoint payload)
      (.send api.sendto (issuedArguments s socket endpoint payload) (s.regs.rsp - 240)
        (api.sendVolatile.homeWrites.map fun w => w.1.val)) := by
  have outside := e.outsideReturns api.sendto (by simp)
  refine ⟨rfl, outside.2.1, outside.1, e.owns, rfl, rfl, ?_, ?_, stack_bytes e api.sendVolatile, ?_⟩
  · intro i within
    change i < (BitVec.ofNat 32 payload.length).toNat at within
    have bound := e.checkedAction.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at within
    let region := actionRegion s (.send endpoint payload)
    have listed : region ∈ inputRegions s (.send endpoint payload) := by simp [region, inputRegions]
    have inside := shift_span (e.dataValid region (List.mem_append_left _ listed))
      (off := 56) (width := payload.length) (Nat.le_refl _) i within
    exact ⟨inside, e.readGrant region (List.mem_append_left _ listed) _ inside⟩
  · intro i within
    change i < (BitVec.ofNat 32 (datagramLayout socket endpoint).length).toNat at within
    have size := sockaddr_length_cases socket endpoint
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at within
    have span := stack_span e (n := 184) (off := 0) (i := i) (by decide) (by omega)
    have inside : (frame s.regs.rsp).Contains (sockaddrAddress s + BitVec.ofNat 64 i) := by
      simpa only [BitVec.add_zero, destination_address] using span
    exact ⟨inside, e.readGrant _ (by simp) _ inside⟩
  · intro i hi
    have inside := stack_span e (n := 240) (off := 40) (i := i) (by decide) (by omega)
    exact ⟨inside, e.readGrant _ (by simp) _ inside⟩

theorem grant_observed_send {api g table socket s endpoint payload}
    (e : ScopedEntry api g table socket (.send endpoint payload) s)
    (o : Observation) (member : o ∈ observedSend api s socket endpoint payload) :
    Granted api g table socket s (.send endpoint payload) o := by
  rw [observedSend] at member
  rcases List.mem_append.mp member with prefixMember | sent
  · rw [sendPrefixTrace] at prefixMember
    rcases List.mem_append.mp prefixMember with setup | imported
    · rcases List.mem_append.mp setup with destination | args
      · exact grant_destination e o destination
      · exact grant_setup_args e o args
    · exact grant_import e .sendto o imported
  · obtain rfl := List.mem_singleton.mp sent
    exact granted_send e

private theorem grant_reply {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (o : Observation) (member : o ∈ replyTestTrace s) :
    Granted api g table socket s act o := by
  simp only [replyTestTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact grant_plain e 128 3 (by decide)
  · exact grant_plain e 131 2 (by decide)

private theorem grant_error {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (o : Observation) (member : o ∈ lastErrorTrace api s) :
    Granted api g table socket s act o := by
  rcases List.mem_append.mp member with imported | result
  · exact grant_import e .lastError o imported
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at result
    rcases result with rfl | rfl
    · have out := e.outsideReturns api.lastError (by simp)
      exact ⟨rfl, out.2.1, out.1, stack_bytes e api.errorVolatile⟩
    · exact grant_plain e 138 3 (by decide)

theorem grant_expected {api g table socket s act} (e : ScopedEntry api g table socket act s)
    (c : Completion) (o : Observation) (member : o ∈ expectedTrace api s socket act c) :
    Granted api g table socket s act o := by
  cases act with
  | other kind =>
    change o ∈ ((headTrace s ++ dispatchTrace s) ++ storeTrace s) ++ returnTailTrace s at member
    rcases List.mem_append.mp member with before | tail
    · rcases List.mem_append.mp before with head | store
      · exact grant_head e o head
      · exact grant_store e o store
    · exact grant_tail e o tail
  | send endpoint payload =>
    by_cases empty : (datagramLayout socket endpoint).length = 0
    · simp only [expectedTrace, empty, if_true] at member
      rcases List.mem_append.mp member with before | tail
      · rcases List.mem_append.mp before with destination | store
        · exact grant_destination e o destination
        · exact grant_store e o store
      · exact grant_tail e o tail
    · cases c
      · simp only [expectedTrace, empty, if_false] at member
        rcases List.mem_append.mp member with before | tail
        · rcases List.mem_append.mp before with send | reply
          · exact grant_observed_send e o send
          · exact grant_reply e o reply
        · exact grant_tail e o tail
      · simp only [expectedTrace, empty, if_false] at member
        rcases List.mem_append.mp member with before | tail
        · rcases List.mem_append.mp before with throughError | store
          · rcases List.mem_append.mp throughError with throughReply | error
            · rcases List.mem_append.mp throughReply with send | reply
              · exact grant_observed_send e o send
              · exact grant_reply e o reply
            · exact grant_error e o error
          · exact grant_store e o store
        · exact grant_tail e o tail

end Discv5.ShellSend.X86_64.Windows
