import Proofs.Discv5ShellSendARM64WindowsPublic

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

private theorem imageGrant {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (site : Nat) (inside : site < 43) :
    Span (code s).Contains (sitePC s.pc site) 4 ∧ s.mem.canExec (sitePC s.pc site) 4 = true :=
  ⟨offset_span e.codeValid (by change 4 * site + 4 ≤ 172; omega), (e.image ⟨site, inside⟩).2.1⟩

private theorem plain {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (site : Nat) (inside : site < 43) :
    Granted sendAPI errorAPI s table socket act (.ordinary ⟨sitePC s.pc site, none, none⟩) :=
  by
  refine ⟨(fun i hi => Or.inl ((imageGrant e site inside).1 i hi)), (imageGrant e site inside).2, ?_, ?_⟩ <;> intro _ _ h <;> contradiction

private theorem readAt {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (site : Nat) (inside : site < 43)
    (r : Region) (member : r ∈ [frame s, context s, actionStorage s act]) (off width : Nat)
    (fits : off + width ≤ r.size) :
    Granted sendAPI errorAPI s table socket act (.ordinary ⟨sitePC s.pc site, some (r.base + BitVec.ofNat 64 off, width), none⟩) := by
  refine ⟨(fun i hi => Or.inl ((imageGrant e site inside).1 i hi)), (imageGrant e site inside).2, ?_, (by intro _ _ h; contradiction)⟩
  intro ptr n eq
  have same := Option.some.inj eq
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have stable : MemoryFrame s s := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ g => g⟩
  refine ⟨?_, read_permission stable (e.read r member) fits⟩
  intro i hi
  have valid : r ∈ [frame s, context s, actionStorage s act, eventStorage s] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp
  have span := offset_span (e.valid r valid) fits i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact .inl (.inl span)
  · exact .inl (.inr (.inl span))
  · exact .inl (.inr (.inr span))

private theorem writeAt {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (site : Nat) (inside : site < 43)
    (r : Region) (member : r ∈ [frame s, eventStorage s]) (off width : Nat) (fits : off + width ≤ r.size) :
    Granted sendAPI errorAPI s table socket act (.ordinary ⟨sitePC s.pc site, none, some (r.base + BitVec.ofNat 64 off, width)⟩) := by
  refine ⟨(fun i hi => Or.inl ((imageGrant e site inside).1 i hi)), (imageGrant e site inside).2, ?_, ?_⟩
  · intro _ _ h; contradiction
  intro ptr n eq
  have same := Option.some.inj eq
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have stable : MemoryFrame s s := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ g => g⟩
  refine ⟨?_, write_permission stable (e.write r member) fits⟩
  intro i hi
  have valid : r ∈ [frame s, context s, actionStorage s act, eventStorage s] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    rcases member with rfl | rfl <;> simp
  have span := offset_span (e.valid r valid) fits i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .inl span
  · exact .inr span

private theorem frameWrites {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (site off : Nat)
    (inside : site < 43) (fits : off + 16 ≤ 192) :
    Granted sendAPI errorAPI s table socket act
      (.ordinary ⟨sitePC s.pc site, none, some ((frame s).base + BitVec.ofNat 64 off, 16)⟩) :=
  writeAt e site inside (frame s) (by simp) off 16 fits

private theorem eventWrites {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (site off : Nat)
    (inside : site < 43) (fits : off + 8 ≤ 24) :
    Granted sendAPI errorAPI s table socket act
      (.ordinary ⟨sitePC s.pc site, none, some ((eventStorage s).base + BitVec.ofNat 64 off, 8)⟩) :=
  writeAt e site inside (eventStorage s) (by simp) off 8 fits

private theorem setupGrant {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (a : Observation)
    (member : a ∈ setupTrace s) : Granted sendAPI errorAPI s table socket act a := by
  simp only [setupTrace, saveTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · simpa [sitePC, savesBase_eq] using frameWrites e 0 128 (by decide) (by decide)
  · exact plain e 1 (by decide)
  · simpa [savesBase_eq, BitVec.add_assoc] using frameWrites e 2 144 (by decide) (by decide)
  · simpa [savesBase_eq, BitVec.add_assoc] using frameWrites e 3 160 (by decide) (by decide)
  · simpa [savesBase_eq, BitVec.add_assoc] using frameWrites e 4 176 (by decide) (by decide)

private theorem preambleGrant {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (a : Observation)
    (member : a ∈ preambleTrace s) : Granted sendAPI errorAPI s table socket act a := by
  simp only [preambleTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain e 6 (by decide)
  · exact plain e 7 (by decide)
  · exact plain e 8 (by decide)
  · exact plain e 9 (by decide)
  · exact eventWrites e 10 0 (by decide) (by decide)
  · exact plain e 11 (by decide)
  · exact eventWrites e 12 8 (by decide) (by decide)
  · exact eventWrites e 13 16 (by decide) (by decide)
  · exact plain e 14 (by decide)
  · have fits : 8 + 8 ≤ (actionStorage s act).size := by cases act <;> simp [actionStorage] <;> omega
    have granted := readAt e 15 (by decide) (actionStorage s act) (by simp) 8 8 fits
    cases act <;> exact granted
  · exact plain e 16 (by decide)
  · exact plain e 17 (by decide)

private theorem callerGrant {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (a : Observation)
    (member : a ∈ callerTrace s) : Granted sendAPI errorAPI s table socket act a := by
  cases List.mem_append.mp member with
  | inl h =>
    rcases List.mem_append.mp h with aSetup | reserve
    · exact setupGrant e a aSetup
    · simp only [reserveTrace, List.mem_cons, List.not_mem_nil, or_false] at reserve
      subst a
      exact plain e 5 (by decide)
  | inr h => exact preambleGrant e a h

private theorem epilogueGrant {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (a : Observation)
    (member : a ∈ epilogueTrace s) : Granted sendAPI errorAPI s table socket act a := by
  simp only [epilogueTrace, restoreTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain e 36 (by decide)
  · exact plain e 37 (by decide)
  · simpa [savesBase_eq, BitVec.add_assoc] using readAt e 38 (by decide) (frame s) (by simp) 176 16 (by change _ ≤ 192; decide)
  · simpa [savesBase_eq, BitVec.add_assoc] using readAt e 39 (by decide) (frame s) (by simp) 160 16 (by change _ ≤ 192; decide)
  · simpa [savesBase_eq, BitVec.add_assoc] using readAt e 40 (by decide) (frame s) (by simp) 144 16 (by change _ ≤ 192; decide)
  · simpa [savesBase_eq] using readAt e 41 (by decide) (frame s) (by simp) 128 16 (by change _ ≤ 192; decide)
  · exact plain e 42 (by decide)


private theorem childInstructionGrant {sendAPI errorAPI table socket dest payload s}
    (e : Entry sendAPI errorAPI table socket (.send dest payload) s) (a : Discv5.ShellSockaddr.ARM64.Observation)
    (whereIn : a ∈ Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s)) :
    Granted sendAPI errorAPI s table socket (.send dest payload) (.child a) := by
  have localGrant := Discv5.ShellSockaddr.ARM64.Windows.grant_trace (childEntry e) a whereIn
  have frameMem := childFrame e
  have actionValid := e.valid (actionStorage s (.send dest payload)) (by simp)
  have stackValid := e.valid (frame s) (by simp)
  have inCode : Span (childCode s).Contains a.pc 4 := by
    intro i inside
    obtain ⟨j, fit, addr⟩ := localGrant.1 i inside
    rw [addr]
    exact Discv5.Bucket.ARM64.offset_in e.childCodeValid fit
  have codeRead : s.mem.canExec a.pc 4 = true := by
    have same := Discv5.ENREndpoint.ARM64.allPerm_same (m := s.mem) (n := (atChild s).mem) (·.x) a.pc 4
      (fun i hi => code_byte e frameMem _ (.inr (inCode i hi)))
    exact same.symm.trans localGrant.2.1
  refine ⟨inCode, codeRead, ?_, ?_⟩
  · intro p n read
    obtain ⟨span, permission⟩ := localGrant.2.2.1 p n read
    have inAction : Span (actionStorage s (.send dest payload)).Contains p n := by
      intro i hi
      obtain ⟨j, fit, addr⟩ := span i hi
      rw [addr]
      exact offset_span actionValid (off := 16) (width := 32) (by change 48 ≤ 56 + payload.length; omega) j fit
    have same := Discv5.ENREndpoint.ARM64.canRead_same (m := s.mem) (n := (atChild s).mem) p n
      (fun i hi => actionByte e frameMem (inAction i hi))
    exact ⟨fun i hi => .inr (.inr (inAction i hi)), same.symm.trans permission⟩
  · intro p n write
    obtain ⟨span, permission⟩ := localGrant.2.2.2 p n write
    have inFrame : Span (frame s).Contains p n := by
      intro i hi
      obtain ⟨j, fit, addr⟩ := span i hi
      rw [addr]
      change (frame s).Contains ((frame s).base + BitVec.ofNat 64 j)
      simpa only [BitVec.add_zero] using offset_span stackValid (off := 0) (width := 32) (by change 32 ≤ 192; decide) j fit
    have same (w : Nat) (ptr : Address) :
        (atChild s).mem.allPerm (fun p => p.w && !p.x) ptr w =
          s.mem.allPerm (fun p => p.w && !p.x) ptr w := by
      induction w generalizing ptr with
      | zero => rfl
      | succ w ih =>
        simp only [Memory.allPerm, frameMem.2.1, ih]
    exact ⟨fun i hi => .inl (inFrame i hi), (same n p).symm.trans permission⟩

private theorem eventGrant {sendAPI errorAPI table socket act s} (e : Entry sendAPI errorAPI table socket act s) (a : Observation)
    (member : a ∈ eventWriteTrace s) : Granted sendAPI errorAPI s table socket act a := by
  simp only [eventWriteTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  subst a
  exact eventWrites e 35 16 (by decide) (by decide)

private theorem throughChildGrant {sendAPI errorAPI table socket dest payload s}
    (e : Entry sendAPI errorAPI table socket (.send dest payload) s) (a : Observation)
    (member : a ∈ throughChild s (Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s))) :
    Granted sendAPI errorAPI s table socket (.send dest payload) a := by
  simp only [throughChild, List.mem_append] at member
  rcases member with ((inCaller | childCall) | child) | familyCheck
  · exact callerGrant e a inCaller
  · simp only [childCallTrace, List.mem_cons, List.not_mem_nil, or_false] at childCall
    rcases childCall with rfl | rfl | rfl | rfl
    · exact plain e 18 (by decide)
    · exact readAt e 19 (by decide) (context s) (by simp) 8 8 (by change 16 ≤ 64; decide)
    · exact plain e 20 (by decide)
    · exact plain e 21 (by decide)
  · obtain ⟨event, h, rfl⟩ := List.mem_map.mp child
    exact childInstructionGrant e event h
  · simp only [familyCheckTrace, List.mem_cons, List.not_mem_nil, or_false] at familyCheck
    rcases familyCheck with rfl | rfl
    · exact plain e 22 (by decide)
    · exact plain e 23 (by decide)

private theorem layoutExact {socket : Socket} {dest : Discv5.ShellSockaddr.UDPEndpoint}
    (someAddr : (sockaddr .windows socket.family dest).length ≠ 0) :
    (sockaddr .windows socket.family dest).length = 16 ∨ (sockaddr .windows socket.family dest).length = 28 := by
  cases dest with
  | ipv4 ep port =>
    by_cases four : (socket.family == 4) = true <;> by_cases six : (socket.family == 6) = true <;>
      simp [sockaddr, Discv5.ShellSockaddr.encoded, four, six] at someAddr ⊢
  | ipv6 ep port =>
    by_cases six : (socket.family == 6) = true <;>
      simp [sockaddr, Discv5.ShellSockaddr.encoded, six] at someAddr ⊢

private theorem transportGrant {sendAPI errorAPI table socket dest payload s}
    (e : Entry sendAPI errorAPI table socket (.send dest payload) s)
    (present : (sockaddr .windows socket.family dest).length ≠ 0) :
    Granted sendAPI errorAPI s table socket (.send dest payload)
      (.send sendAPI (nativeCall socket s payload.length (sockaddr .windows socket.family dest).length)) := by
  let n := (sockaddr .windows socket.family dest).length
  have nNat : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := layoutBound socket dest; omega)]
  have pNat : (BitVec.ofNat 32 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := e.wellFormed.2; omega)]
  have lengthWords : BitVec.ofNat 32 n = 16#32 ∨ BitVec.ofNat 32 n = 28#32 :=
    (layoutExact present).elim (fun l => .inl (congrArg (BitVec.ofNat 32) l))
      (fun l => .inr (congrArg (BitVec.ofNat 32) l))
  have stable : MemoryFrame s s := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ grant => grant⟩
  refine ⟨rfl, e.sendLoaded.2.2.2.2, rfl, rfl, e.owns, rfl, rfl, lengthWords, ?_, ?_, ?_, ?_⟩
  · change Span (actionStorage s (.send dest payload)).Contains (s.readReg64 .x1 + 56#64)
      (BitVec.ofNat 32 payload.length).toNat
    rw [pNat]
    exact offset_span (e.valid (actionStorage s (.send dest payload)) (by simp)) (off := 56)
      (by change 56 + payload.length ≤ 56 + payload.length; omega)
  · change s.mem.canRead (s.readReg64 .x1 + 56#64) (BitVec.ofNat 32 payload.length).toNat = true
    rw [pNat]
    exact read_permission stable (e.read (actionStorage s (.send dest payload)) (by simp)) (off := 56)
      (by change 56 + payload.length ≤ 56 + payload.length; omega)
  · change Span (frame s).Contains (sockaddrAddress s) (BitVec.ofNat 32 n).toNat
    rw [nNat]
    simpa [sockaddrAddress] using offset_span (e.valid (frame s) (by simp)) (off := 0)
      (width := n) (by change 0 + n ≤ 192; have := layoutBound socket dest; omega)
  · change s.mem.canRead (sockaddrAddress s) (BitVec.ofNat 32 n).toNat = true
    rw [nNat]
    simpa [sockaddrAddress] using read_permission stable (e.read (frame s) (by simp)) (off := 0)
      (width := n) (by change 0 + n ≤ 192; have := layoutBound socket dest; omega)

private theorem thunkGrant {sendAPI errorAPI table socket act s}
    (e : Entry sendAPI errorAPI table socket act s) (name : Import) (a : Observation)
    (member : a ∈ thunkTrace s.pc name) : Granted sendAPI errorAPI s table socket act a := by
  have loaded : ImportLoaded (thunkWords name) (thunkPC s.pc name) (thunkSlot s.pc name)
      (apiAddress sendAPI errorAPI name) s.mem := by
    have ⟨send, error⟩ := thunkSlots s.pc
    cases name
    · rw [send]; exact e.sendLoaded
    · rw [error]; exact e.errorLoaded
  have textValid : (Region.mk (thunkPC s.pc name) 12).Valid := e.importValid _ (by cases name <;> simp [imports, thunkPC])
  have slots := thunkSlots s.pc
  have slotValid : (Region.mk (thunkSlot s.pc name) 8).Valid := e.importValid _ (by cases name <;> simp [imports, slots.1, slots.2])
  have exec (i : Fin 3) :
      Span (fun p => (code s).Contains p ∨ (Region.mk (sendThunk s.pc) 12).Contains p ∨
        (Region.mk (errorThunk s.pc) 12).Contains p) (sitePC (thunkPC s.pc name) i.val) 4 ∧
        s.mem.canExec (sitePC (thunkPC s.pc name) i.val) 4 = true := by
    refine ⟨?_, (loaded.1 i).2.1⟩
    intro j hi
    have within := offset_span textValid (off := 4 * i.val) (width := 4)
      (by have := i.isLt; change 4 * i.val + 4 ≤ 12; omega) j hi
    cases name
    · exact .inr (.inl within)
    · exact .inr (.inr within)
  simp only [thunkTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨(exec 0).1, (exec 0).2, by intro _ _ h; contradiction, by intro _ _ h; contradiction⟩
  · refine ⟨(exec 1).1, (exec 1).2, ?_, by intro _ _ h; contradiction⟩
    intro ptr width observed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj observed)
    refine ⟨?_, loaded.2.1⟩
    intro i hi
    have span := offset_span slotValid (off := 0) (width := 8) (by change 8 ≤ 8; decide)
    have inside := span i hi
    simp only [BitVec.add_zero] at inside
    cases name
    · exact .inr (.inl (slots.1 ▸ inside))
    · exact .inr (.inr (slots.2 ▸ inside))
  · exact ⟨(exec 2).1, (exec 2).2, by intro _ _ h; contradiction, by intro _ _ h; contradiction⟩

private theorem issueGrant {sendAPI errorAPI table socket dest payload s c}
    (e : Entry sendAPI errorAPI table socket (.send dest payload) s)
    (present : (sockaddr .windows socket.family dest).length ≠ 0) (a : Observation)
    (member : a ∈ issueTrace s sendAPI (Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s))
      (effect socket dest payload s c).call) :
    Granted sendAPI errorAPI s table socket (.send dest payload) a := by
  simp only [issueTrace, List.mem_append] at member
  rcases member with (child | setup) | call
  · exact throughChildGrant e a child
  · simp only [sendSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with rfl | rfl | rfl | rfl | rfl | rfl
    · exact plain e 24 (by decide)
    · exact readAt e 25 (by decide) (context s) (by simp) 0 8 (by change 8 ≤ 64; decide)
    · exact plain e 26 (by decide)
    · exact readAt e 27 (by decide) (actionStorage s (.send dest payload)) (by simp) 48 8
        (by change 56 ≤ 56 + payload.length; omega)
    · exact plain e 28 (by decide)
    · exact plain e 29 (by decide)
  · simp only [callTrace, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at call
    rcases call with rfl | thunk | rfl
    · exact plain e 30 (by decide)
    · exact thunkGrant e .sendto a thunk
    · exact transportGrant e present

private theorem errorGrant {sendAPI errorAPI table socket act s}
    (e : Entry sendAPI errorAPI table socket act s) (a : Observation)
    (member : a ∈ errorTrace s errorAPI) : Granted sendAPI errorAPI s table socket act a := by
  simp only [errorTrace, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | thunk | rfl | rfl
  · exact plain e 33 (by decide)
  · exact thunkGrant e .getError a thunk
  · exact ⟨rfl, e.errorLoaded.2.2.2.2⟩
  · exact plain e 34 (by decide)

theorem traceGranted {sendAPI errorAPI table socket act s}
    (e : Entry sendAPI errorAPI table socket act s) (c : Completion) (a : Observation)
    (member : a ∈ expectedTrace sendAPI errorAPI socket act c s) :
    Granted sendAPI errorAPI s table socket act a := by
  have status (h : a ∈ statusTrace s.pc) : Granted sendAPI errorAPI s table socket act a := by
    simp only [statusTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact plain e 31 (by decide)
    · exact plain e 32 (by decide)
  cases act with
  | other kind =>
    simp only [expectedTrace, List.mem_append] at member
    rcases member with (caller | written) | tail
    · exact callerGrant e a caller
    · exact eventGrant e a written
    · exact epilogueGrant e a tail
  | send dest payload =>
    by_cases empty : (sockaddr .windows socket.family dest).length = 0
    · simp only [expectedTrace, if_pos empty, List.mem_append] at member
      rcases member with (child | written) | tail
      · exact throughChildGrant e a child
      · exact eventGrant e a written
      · exact epilogueGrant e a tail
    · cases c with
      | accepted count =>
        simp only [expectedTrace, if_neg empty, List.mem_append] at member
        rcases member with (issue | checked) | tail
        · exact issueGrant (c := .accepted count) e empty a issue
        · exact status checked
        · exact epilogueGrant e a tail
      | rejected errno =>
        simp only [expectedTrace, if_neg empty, List.mem_append] at member
        rcases member with (((issue | checked) | error) | written) | tail
        · exact issueGrant (c := .rejected errno) e empty a issue
        · exact status checked
        · exact errorGrant e a error
        · exact eventGrant e a written
        · exact epilogueGrant e a tail

end Discv5.ShellSend.ARM64.Windows
