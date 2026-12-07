import Proofs.Discv5SendPacketARM64Run

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access offset_in)

set_option maxRecDepth 5000
set_option maxHeartbeats 850000

def BodyExit (s : State) (stop : Address) : Prop :=
  stop = continuation s ∨ ¬ (callerCode s).Contains stop

private theorem site_inside {actual : Nat} {s : State} (entry : Entry actual s) (i : Site) :
    (callerCode s).Contains (sitePC s.pc i) :=
  offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (by
    change 4 * i.val < 136
    have := i.isLt
    omega)

theorem replay_unique {actual : Nat} {s initial : State} (entry : Entry actual s)
    {a b : State} {left right : List Access}
    (one : Replay s.pc (continuation s) initial left a)
    (two : Replay s.pc (continuation s) initial right b)
    (stoppedA : BodyExit s a.pc) (stoppedB : BodyExit s b.pc) :
    a = b ∧ left = right := by
  induction one generalizing b right with
  | done current =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next i _ internal pc _ _ =>
      exact False.elim (stoppedA.elim internal (fun outside => outside (pc.symm ▸ site_inside entry i)))
  | next i live internal pc fetched tail ih =>
    cases two with
    | done => exact False.elim (stoppedB.elim internal (fun outside => outside (pc.symm ▸ site_inside entry i)))
    | next j _ _ _ other rest =>
      rw [fetched] at other
      obtain rfl := Option.some.inj other
      obtain ⟨same, events⟩ := ih rest stoppedA stoppedB
      exact ⟨same, congrArg (List.cons _) events⟩

theorem action_outside {actual : Nat} {s : State} (entry : Entry actual s) :
    ¬(callerCode s).Contains (actionPC s.pc) := by
  intro inside
  have apc := (action_layout entry).1
  have low := entry.codeBelow
  change s.pc.toNat ≤ (actionPC s.pc).toNat ∧ (actionPC s.pc).toNat < s.pc.toNat + 136 at inside
  omega

theorem copy_outside {actual : Nat} {s : State} (entry : Entry actual s) :
    ¬(callerCode s).Contains (copyPC s.pc) := by
  intro inside
  have low := entry.codeBelow
  have cpc : (copyPC s.pc).toNat = s.pc.toNat - 6512 := BitVec.toNat_sub_of_le low
  change s.pc.toNat ≤ (copyPC s.pc).toNat ∧ (copyPC s.pc).toNat < s.pc.toNat + 136 at inside
  omega

theorem replay_to {actual : Nat} {s initial : State} (entry : Entry actual s)
    {a b : State} {left right : List Access} {stop : Address}
    (one : Replay s.pc (continuation s) initial left a)
    (two : Replay s.pc (continuation s) initial right b)
    (pcA : a.pc = stop) (pcB : b.pc = stop) (outside : BodyExit s stop) :
    a = b ∧ left = right :=
  replay_unique entry one two (pcA.symm ▸ outside) (pcB.symm ▸ outside)

theorem replay_to_action {actual : Nat} {s t : State} (entry : Entry actual s)
    {trace : List Access} (first : Replay s.pc (continuation s) s trace t) (pc : t.pc = actionPC s.pc) :
    t = actionEntryState s ∧ trace = enterTrace s :=
  replay_to entry first (prepare entry) pc rfl (.inr (action_outside entry))

theorem same_action {actual : Nat} {s a b c d : State} {ab cb : List Access}
    {left right : Discv5.Action.ARM64.Transcript} (action : CheckedAction) (entry : Entry actual s)
    (preA : Replay s.pc (continuation s) s ab a) (atA : a.pc = actionPC s.pc)
    (preC : Replay s.pc (continuation s) s cb c) (atC : c.pc = actionPC s.pc)
    (one : Discv5.Action.ARM64.Completed a b left) (two : Discv5.Action.ARM64.Completed c d right) :
    ab = cb ∧ b = d ∧ left = right := by
  obtain ⟨rfl, leftPrefix⟩ := replay_to_action entry preA atA
  obtain ⟨rfl, rightPrefix⟩ := replay_to_action entry preC atC
  obtain ⟨_, _, _, _, uniq⟩ := action.termination actual (actionEntryState s) (action_caller entry)
  obtain ⟨l, lt⟩ := uniq b left one
  obtain ⟨r, rt⟩ := uniq d right two
  exact ⟨leftPrefix.trans rightPrefix.symm, l.trans r.symm, lt.trans rt.symm⟩

theorem replay_single_unique {base stop : Address} {s a b : State} {left right : List Access}
    (one : Replay base stop s left a) (two : Replay base stop s right b)
    (lengthA : left.length = 1) (lengthB : right.length = 1) :
    a = b ∧ left = right := by
  cases one with
  | done => simp at lengthA
  | next _ _ _ _ fetched tail =>
    cases two with
    | done => simp at lengthB
    | next _ _ _ _ fetched' rest =>
      rw [fetched] at fetched'
      obtain rfl := Option.some.inj fetched'
      cases tail with
      | next => simp at lengthA
      | done =>
        cases rest with
        | next => simp at lengthB
        | done => exact ⟨rfl,rfl⟩

structure EndpointReady (s v : State) : Prop where
  fits : Fits s
  output : v.readReg64 .x0 = (actionBytes s).base
  listReg : v.readReg64 (.gpr 20) = byteList s
  lengthReg : v.readReg64 (.gpr 21) = s.mem.read64 (lengthField s)
  spec : CopySpec s (endpointEntry s v) (endpoint s) 16 22
  boundary : Boundary s (endpointEntry s v).mem
  path : Replay s.pc (continuation s) v (payloadTrace s) (endpointEntry s v)

theorem endpoint_ready {actual : Nat} {s v : State} {events : Discv5.Action.ARM64.Transcript}
    (action : CheckedAction) (entry : Entry actual s)
    (acted : Discv5.Action.ARM64.Completed (actionEntryState s) v events) (nonzero : v.readReg64 .x0 ≠ 0) :
    EndpointReady s v := by
  let u := actionEntryState s
  have valid := action_caller entry
  obtain ⟨pc, live, sp, regs⟩ := action.abi actual u v events valid acted
  have result := action.reference actual u v events valid acted
  have p := (action.memorySafety actual u v events valid acted).2.2
  have perms : ∀ a, v.mem.perm a = s.mem.perm a := by
    intro a
    refine (p a).trans ?_
    change (actionEntryState s).mem.perm a = _
    rw [action_memory]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
  obtain ⟨boundary, projected⟩ := action_result entry result perms
  have fits : Fits s := by
    by_cases fits : Fits s
    · exact fits
    · rw [if_neg fits] at projected
      exact (nonzero projected.1).elim
  rw [if_pos fits] at projected
  exact ⟨fits, projected.1, regs 20 (by decide) (by decide) (by decide) (by decide),
    regs 21 (by decide) (by decide) (by decide) (by decide),
    endpoint_spec entry projected.1 (regs 19 (by decide) (by decide) (by decide) (by decide)) live sp,
    boundary, payload entry (boundary.callerImage entry) live pc nonzero⟩

theorem completed_copy {actual : Nat} {s c t : State} {events : List Discv5.Copy.ARM64.Observation}
    {source : Region} {offset : Nat} {resume : Site}
    (checked : CheckedCopy) (entry : Entry actual s) (boundary : Boundary s c.mem) (fits : Fits s)
    (spec : CopySpec s c source offset resume) (run : Discv5.Copy.ARM64.Completed c t events) :
    Copied s c t events source offset resume := by
  have valid := call_copy_entry entry boundary fits spec
  obtain ⟨w, trace, canonical, _, budget, bound, unique, _⟩ := checked.termination c valid
  obtain ⟨rfl, rfl⟩ := unique t events run
  rw [spec.size] at budget bound
  exact copy_observations checked entry boundary fits spec canonical budget bound

theorem copy_unique {actual : Nat} {s c t u : State} {e f : List Discv5.Copy.ARM64.Observation}
    {source : Region} {offset : Nat} {resume : Site}
    (checked : CheckedCopy) (entry : Entry actual s) (boundary : Boundary s c.mem) (fits : Fits s)
    (spec : CopySpec s c source offset resume)
    (left : Discv5.Copy.ARM64.Completed c t e) (right : Discv5.Copy.ARM64.Completed c u f) : t = u ∧ e = f := by
  obtain ⟨w, trace, _, _, _, _, unique, _⟩ := checked.termination c (call_copy_entry entry boundary fits spec)
  obtain ⟨state, events⟩ := unique t e left
  obtain ⟨state', events'⟩ := unique u f right
  exact ⟨state.trans state'.symm, events.trans events'.symm⟩

structure PacketReady (s v w : State) : Prop where
  endpoint : EndpointReady s v
  output : w.readReg64 (.gpr 22) = (actionBytes s).base
  spec : CopySpec s (copyEntryState s w) (input s) 56 27
  boundary : Boundary s (copyEntryState s w).mem
  path : Replay s.pc (continuation s) w (packetTrace s w) (copyEntryState s w)

theorem packet_ready {actual : Nat} {s v w : State} {idTrace : List Discv5.Copy.ARM64.Observation}
    (copy : CheckedCopy) (entry : Entry actual s) (first : EndpointReady s v)
    (idDone : Discv5.Copy.ARM64.Completed (endpointEntry s v) w idTrace) : PacketReady s v w := by
  have copied := completed_copy copy entry first.boundary first.fits first.spec idDone
  obtain ⟨out, list, count⟩ := endpoint_keeps copied.kept first.output first.listReg first.lengthReg
  have sp : w.sp = (stack s).base := (congrArg State.sp copied.kept).trans first.spec.sp
  have between := copy_boundary entry copied.boundary first.fits out
  have writable : w.mem.canWrite (w.readReg64 (.gpr 22) + 48#64) 8 = true := by
    rw [out]
    exact payload_writable entry copied.boundary first.fits 48 8
      (by have bound := (packet_length_bounds (packetLength s)).1; omega)
  exact ⟨first, out, packet_spec entry out list count copied.native.2.2 sp, between,
    packet_setup entry (copied.boundary.callerImage entry) (between.callerImage entry)
      copied.native.2.2 copied.resume writable⟩

theorem completed_unique {actual : Nat} {s t v : State} {trace other : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry actual s)
    (left : Completed s t trace) (right : Completed s v other) : t = v ∧ trace = other := by
  cases left with
  | dropped pre pc _ actionA zero branch len _ tail returned =>
    cases right with
    | dropped pre' pc' _ actionB zero' branch' len' _ tail' returned' =>
      obtain ⟨rfl, rfl, rfl⟩ := same_action action entry pre pc pre' pc' actionA actionB
      obtain ⟨rfl, rfl⟩ := replay_single_unique branch branch' len len'
      obtain ⟨rfl, rfl⟩ := replay_to entry tail tail' returned returned' (.inl rfl)
      exact ⟨rfl, rfl⟩
    | emitted pre' pc' _ actionB nz _ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨_, rfl, _⟩ := same_action action entry pre pc pre' pc' actionA actionB
      exact (nz zero).elim
  | emitted pre pc _ actionA nz body atId _ idA batch atRecord _ recA tail returned =>
    cases right with
    | dropped pre' pc' _ actionB zero _ _ _ _ _ =>
      obtain ⟨_, rfl, _⟩ := same_action action entry pre pc pre' pc' actionA actionB
      exact (nz zero).elim
    | emitted pre' pc' _ actionB _ body' atId' _ idB batch' atRecord' _ recB tail' returned' =>
      obtain ⟨rfl, rfl, rfl⟩ := same_action action entry pre pc pre' pc' actionA actionB
      obtain ⟨rfl, _⟩ := replay_to_action entry pre pc
      have first := endpoint_ready action entry actionA nz
      obtain ⟨rfl, rfl⟩ := replay_to entry body first.path atId rfl (.inr (copy_outside entry))
      obtain ⟨rfl, rfl⟩ := replay_to entry body' first.path atId' rfl (.inr (copy_outside entry))
      obtain ⟨rfl, rfl⟩ := copy_unique copy entry first.boundary first.fits first.spec idA idB
      have second := packet_ready copy entry first idA
      obtain ⟨rfl, rfl⟩ := replay_to entry batch second.path atRecord rfl (.inr (copy_outside entry))
      obtain ⟨rfl, rfl⟩ := replay_to entry batch' second.path atRecord' rfl (.inr (copy_outside entry))
      obtain ⟨rfl, rfl⟩ := copy_unique copy entry second.boundary first.fits second.spec recA recB
      obtain ⟨rfl, rfl⟩ := replay_to entry tail tail' returned returned' (.inl rfl)
      exact ⟨rfl, rfl⟩

end Discv5.SendPacket.ARM64
