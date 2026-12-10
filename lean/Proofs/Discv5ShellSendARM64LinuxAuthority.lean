import Proofs.Discv5ShellSendARM64LinuxPublic

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

private theorem imageGrant {table socket act s} (e : Entry table socket act s) (site : Nat) (inside : site < 42) :
    Span (code s).Contains (sitePC s.pc site) 4 ∧ s.mem.canExec (sitePC s.pc site) 4 = true :=
  ⟨offset_span e.codeValid (by change 4 * site + 4 ≤ 168; omega), (e.image ⟨site, inside⟩).2.1⟩

private theorem plain {table socket act s} (e : Entry table socket act s) (site : Nat) (inside : site < 42) :
    Granted s table socket act (.ordinary ⟨sitePC s.pc site, none, none⟩) :=
  by
  refine ⟨(imageGrant e site inside).1, (imageGrant e site inside).2, ?_, ?_⟩ <;> intro _ _ h <;> contradiction

private theorem readAt {table socket act s} (e : Entry table socket act s) (site : Nat) (inside : site < 42)
    (r : Region) (member : r ∈ [frame s, context s, actionStorage s act]) (off width : Nat)
    (fits : off + width ≤ r.size) :
    Granted s table socket act (.ordinary ⟨sitePC s.pc site, some (r.base + BitVec.ofNat 64 off, width), none⟩) := by
  refine ⟨(imageGrant e site inside).1, (imageGrant e site inside).2, ?_, (by intro _ _ h; contradiction)⟩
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
  · exact .inl span
  · exact .inr (.inl span)
  · exact .inr (.inr span)

private theorem writeAt {table socket act s} (e : Entry table socket act s) (site : Nat) (inside : site < 42)
    (r : Region) (member : r ∈ [frame s, eventStorage s]) (off width : Nat) (fits : off + width ≤ r.size) :
    Granted s table socket act (.ordinary ⟨sitePC s.pc site, none, some (r.base + BitVec.ofNat 64 off, width)⟩) := by
  refine ⟨(imageGrant e site inside).1, (imageGrant e site inside).2, ?_, ?_⟩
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

private theorem frameWrites {table socket act s} (e : Entry table socket act s) (site off : Nat)
    (inside : site < 42) (fits : off + 16 ≤ 192) :
    Granted s table socket act
      (.ordinary ⟨sitePC s.pc site, none, some ((frame s).base + BitVec.ofNat 64 off, 16)⟩) :=
  writeAt e site inside (frame s) (by simp) off 16 fits

private theorem eventWrites {table socket act s} (e : Entry table socket act s) (site off : Nat)
    (inside : site < 42) (fits : off + 8 ≤ 24) :
    Granted s table socket act
      (.ordinary ⟨sitePC s.pc site, none, some ((eventStorage s).base + BitVec.ofNat 64 off, 8)⟩) :=
  writeAt e site inside (eventStorage s) (by simp) off 8 fits

private theorem setupGrant {table socket act s} (e : Entry table socket act s) (a : Observation)
    (member : a ∈ setupTrace s) : Granted s table socket act a := by
  simp only [setupTrace, saveTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · simpa only [sitePC, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      frameWrites e 0 0 (by decide) (by decide)
  · exact plain e 1 (by decide)
  · exact frameWrites e 2 16 (by decide) (by decide)
  · exact frameWrites e 3 32 (by decide) (by decide)
  · exact frameWrites e 4 48 (by decide) (by decide)

private theorem preambleGrant {table socket act s} (e : Entry table socket act s) (a : Observation)
    (member : a ∈ preambleTrace s) : Granted s table socket act a := by
  simp only [preambleTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain e 5 (by decide)
  · exact plain e 6 (by decide)
  · exact plain e 7 (by decide)
  · exact plain e 8 (by decide)
  · exact eventWrites e 9 0 (by decide) (by decide)
  · exact plain e 10 (by decide)
  · exact eventWrites e 11 8 (by decide) (by decide)
  · exact eventWrites e 12 16 (by decide) (by decide)
  · exact plain e 13 (by decide)
  · have fits : 8 + 8 ≤ (actionStorage s act).size := by cases act <;> simp [actionStorage] <;> omega
    have granted := readAt e 14 (by decide) (actionStorage s act) (by simp) 8 8 fits
    cases act <;> exact granted
  · exact plain e 15 (by decide)
  · exact plain e 16 (by decide)

private theorem callerGrant {table socket act s} (e : Entry table socket act s) (a : Observation)
    (member : a ∈ callerTrace s) : Granted s table socket act a := by
  cases List.mem_append.mp member with
  | inl h => exact setupGrant e a h
  | inr h => exact preambleGrant e a h

private theorem epilogueGrant {table socket act s} (e : Entry table socket act s) (a : Observation)
    (member : a ∈ epilogueTrace s) : Granted s table socket act a := by
  simp only [epilogueTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain e 36 (by decide)
  · exact readAt e 37 (by decide) (frame s) (by simp) 48 16 (by change 64 ≤ 192; decide)
  · exact readAt e 38 (by decide) (frame s) (by simp) 32 16 (by change 48 ≤ 192; decide)
  · exact readAt e 39 (by decide) (frame s) (by simp) 16 16 (by change 32 ≤ 192; decide)
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      readAt e 40 (by decide) (frame s) (by simp) 0 16 (by change 16 ≤ 192; decide)
  · exact plain e 41 (by decide)


private theorem childInstructionGrant {table socket dest payload s}
    (e : Entry table socket (.send dest payload) s) (a : Discv5.ShellSockaddr.ARM64.Observation)
    (whereIn : a ∈ Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s)) :
    Granted s table socket (.send dest payload) (.child a) := by
  have localGrant := Discv5.ShellSockaddr.ARM64.Linux.grant_trace (childEntry e) a whereIn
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
      exact offset_span stackValid (off := 64) (width := 32) (by change 96 ≤ 192; decide) j fit
    have same (w : Nat) (ptr : Address) :
        (atChild s).mem.allPerm (fun p => p.w && !p.x) ptr w =
          s.mem.allPerm (fun p => p.w && !p.x) ptr w := by
      induction w generalizing ptr with
      | zero => rfl
      | succ w ih =>
        simp only [Memory.allPerm, frameMem.2.1, ih]
    exact ⟨fun i hi => .inl (inFrame i hi), (same n p).symm.trans permission⟩

private theorem eventGrant {table socket act s} (e : Entry table socket act s) (a : Observation)
    (member : a ∈ eventWriteTrace s) : Granted s table socket act a := by
  simp only [eventWriteTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  subst a
  exact eventWrites e 35 16 (by decide) (by decide)

private theorem throughChildGrant {table socket dest payload s}
    (e : Entry table socket (.send dest payload) s) (a : Observation)
    (member : a ∈ throughChild s (Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s))) :
    Granted s table socket (.send dest payload) a := by
  simp only [throughChild, List.mem_append] at member
  rcases member with ((inCaller | childCall) | child) | familyCheck
  · exact callerGrant e a inCaller
  · simp only [childCallTrace, List.mem_cons, List.not_mem_nil, or_false] at childCall
    rcases childCall with rfl | rfl | rfl | rfl
    · exact plain e 17 (by decide)
    · exact readAt e 18 (by decide) (context s) (by simp) 8 8 (by change 16 ≤ 64; decide)
    · exact plain e 19 (by decide)
    · exact plain e 20 (by decide)
  · obtain ⟨event, h, rfl⟩ := List.mem_map.mp child
    exact childInstructionGrant e event h
  · simp only [familyCheckTrace, List.mem_cons, List.not_mem_nil, or_false] at familyCheck
    rcases familyCheck with rfl | rfl
    · exact plain e 21 (by decide)
    · exact plain e 22 (by decide)

private theorem layoutExact {socket : Socket} {dest : Discv5.ShellSockaddr.UDPEndpoint}
    (someAddr : (sockaddr .linux socket.family dest).length ≠ 0) :
    (sockaddr .linux socket.family dest).length = 16 ∨ (sockaddr .linux socket.family dest).length = 28 := by
  cases dest with
  | ipv4 ep port =>
    by_cases four : (socket.family == 4) = true <;> by_cases six : (socket.family == 6) = true <;>
      simp [sockaddr, Discv5.ShellSockaddr.encoded, four, six] at someAddr ⊢
  | ipv6 ep port =>
    by_cases six : (socket.family == 6) = true <;>
      simp [sockaddr, Discv5.ShellSockaddr.encoded, six] at someAddr ⊢

private theorem syscallGrant {table socket dest payload s}
    (e : Entry table socket (.send dest payload) s)
    (present : (sockaddr .linux socket.family dest).length ≠ 0) :
    Granted s table socket (.send dest payload)
      (.send (sitePC s.pc 30) (nativeCall socket s payload.length (sockaddr .linux socket.family dest).length)) := by
  let n := (sockaddr .linux socket.family dest).length
  have nBound : n ≤ 32 := layoutBound socket dest
  have nNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have pNat : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := e.wellFormed.2; omega)]
  have lengths := layoutExact present
  have lengthWords : BitVec.ofNat 64 n = 16#64 ∨ BitVec.ofNat 64 n = 28#64 :=
    lengths.elim (fun l => .inl (congrArg (BitVec.ofNat 64) l)) (fun l => .inr (congrArg (BitVec.ofNat 64) l))
  have stable : MemoryFrame s s := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ grant => grant⟩
  have path := imageGrant e 30 (by decide)
  refine ⟨path.1, path.2, rfl, rfl, rfl, e.owns, rfl, rfl, lengthWords, ?_, ?_, ?_, ?_⟩
  · change Span (actionStorage s (.send dest payload)).Contains (s.readReg64 .x1 + 56#64)
      (BitVec.ofNat 64 payload.length).toNat
    rw [pNat]
    exact offset_span (e.valid (actionStorage s (.send dest payload)) (by simp)) (off := 56)
      (by change 56 + payload.length ≤ 56 + payload.length; omega)
  · change s.mem.canRead (s.readReg64 .x1 + 56#64) (BitVec.ofNat 64 payload.length).toNat = true
    rw [pNat]
    exact read_permission stable (e.read (actionStorage s (.send dest payload)) (by simp)) (off := 56)
      (by change 56 + payload.length ≤ 56 + payload.length; omega)
  · change Span (frame s).Contains (sockaddrAddress s) (BitVec.ofNat 64 n).toNat
    rw [nNat]
    exact offset_span (e.valid (frame s) (by simp)) (off := 64) (by change 64 + n ≤ 192; omega)
  · change s.mem.canRead (sockaddrAddress s) (BitVec.ofNat 64 n).toNat = true
    rw [nNat]
    exact read_permission stable (e.read (frame s) (by simp)) (off := 64) (by change 64 + n ≤ 192; omega)

private theorem callGrant {table socket dest payload s} (e : Entry table socket (.send dest payload) s)
    (present : (sockaddr .linux socket.family dest).length ≠ 0) (a : Observation)
    (member : a ∈ callTrace socket s payload.length (sockaddr .linux socket.family dest).length) :
    Granted s table socket (.send dest payload) a := by
  simp only [callTrace, syscallSetupTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain e 23 (by decide)
  · exact readAt e 24 (by decide) (context s) (by simp) 0 8 (by change 8 ≤ 64; decide)
  · exact plain e 25 (by decide)
  · exact readAt e 26 (by decide) (actionStorage s (.send dest payload)) (by simp) 48 8
      (by change 56 ≤ 56 + payload.length; omega)
  · exact plain e 27 (by decide)
  · exact plain e 28 (by decide)
  · exact plain e 29 (by decide)
  · exact syscallGrant e present
  · exact plain e 31 (by decide)

theorem traceGranted {table socket act s} (e : Entry table socket act s) (c : Completion) (a : Observation)
    (member : a ∈ expectedTrace socket act c s) : Granted s table socket act a := by
  cases act with
  | other kind =>
    simp only [expectedTrace, List.mem_append] at member
    rcases member with (caller | written) | tail
    · exact callerGrant e a caller
    · exact eventGrant e a written
    · exact epilogueGrant e a tail
  | send dest payload =>
    by_cases empty : (sockaddr .linux socket.family dest).length = 0
    · simp only [expectedTrace, if_pos empty, List.mem_append] at member
      rcases member with (child | written) | tail
      · exact throughChildGrant e a child
      · exact eventGrant e a written
      · exact epilogueGrant e a tail
    · simp only [expectedTrace, if_neg empty, issuedTrace, List.mem_append] at member
      rcases member with (prior | status) | tail
      · rcases prior with child | call
        · exact throughChildGrant e a child
        · exact callGrant e empty a call
      · cases c with
        | accepted count =>
          simp only [acceptedTrace, List.mem_cons, List.not_mem_nil, or_false] at status
          rcases status with rfl | rfl
          · exact plain e 32 (by decide)
          · exact plain e 33 (by decide)
        | rejected errno =>
          simp only [failedTrace, List.cons_append, List.nil_append, List.mem_cons] at status
          rcases status with rfl | rfl | event
          · exact plain e 32 (by decide)
          · exact plain e 34 (by decide)
          · exact eventGrant e a event
      · exact epilogueGrant e a tail

end Discv5.ShellSend.ARM64.Linux
