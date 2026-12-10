import Proofs.Discv5ShellSendARM64LinuxStorage

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (slot saveOrder)
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem Ambient.transfer {s t u : State} (prior : Ambient s t) (next : Ambient t u) : Ambient s u :=
  ⟨next.state.trans prior.state, next.x18.trans prior.x18, next.x25.trans prior.x25,
   next.x26.trans prior.x26, next.x27.trans prior.x27, next.x28.trans prior.x28⟩

def epilogueTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 36, none, none⟩,
   .ordinary ⟨sitePC s.pc 37, some ((frame s).base + 48, 16), none⟩,
   .ordinary ⟨sitePC s.pc 38, some ((frame s).base + 32, 16), none⟩,
   .ordinary ⟨sitePC s.pc 39, some ((frame s).base + 16, 16), none⟩,
   .ordinary ⟨sitePC s.pc 40, some ((frame s).base, 16), none⟩,
   .ordinary ⟨sitePC s.pc 41, none, none⟩]

theorem restoreProperties {table socket act s t} (entry : Entry table socket act s) (c : Completion)
    (stable : MemoryFrame s t) (saved : Saved s t) (running : t.status = .Running)
    (sp : t.sp = (frame s).base) (pc : t.pc = sitePC s.pc 36) :
    Replay c s.pc (continuation s) t (epilogueTrace s) [] (returnState t) ∧
    (returnState t).pc = continuation s ∧ (returnState t).sp = s.sp ∧
    abiRegisters s (returnState t) ∧ (returnState t).readReg64 .x0 = 0#64 := by
  have a : t.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [sp]
    exact frame_aligned entry
  have readable (off : Nat) (member : off ∈ [0, 8, 16, 24, 32, 40, 48, 56]) :
      t.mem.canRead (t.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [sp]
    apply read_permission stable (entry.read (frame s) (by simp))
    change off + 8 ≤ 192
    simp at member
    omega
  have walk := epilogue entry c stable running pc a readable
  rw [sp] at walk
  have p0 := stackSavedPair entry saved 0 (by decide)
  have p1 := stackSavedPair entry saved 1 (by decide)
  have p2 := stackSavedPair entry saved 2 (by decide)
  have p3 := stackSavedPair entry saved 3 (by decide)
  have s20 : t.mem.read64 (t.sp + 16#64 + 8#64) = s.readReg64 (.gpr 20) := by
    rw [sp, BitVec.add_assoc]
    exact p1.2
  have s22 : t.mem.read64 (t.sp + 32#64 + 8#64) = s.readReg64 (.gpr 22) := by
    rw [sp, BitVec.add_assoc]
    exact p2.2
  have s24 : t.mem.read64 (t.sp + 48#64 + 8#64) = s.readReg64 (.gpr 24) := by
    rw [sp, BitVec.add_assoc]
    exact p3.2
  have s19 : t.mem.read64 (t.sp + 16#64) = s.readReg64 (.gpr 19) := by rw [sp]; exact p1.1
  have s21 : t.mem.read64 (t.sp + 32#64) = s.readReg64 (.gpr 21) := by rw [sp]; exact p2.1
  have s23 : t.mem.read64 (t.sp + 48#64) = s.readReg64 (.gpr 23) := by rw [sp]; exact p3.1
  have s29 : t.mem.read64 t.sp = s.readReg64 (.gpr 29) := by
    have h := p0.1
    change t.mem.read64 ((frame s).base + 0#64) = s.readReg64 (.gpr 29) at h
    rw [BitVec.add_zero] at h
    rw [sp]
    exact h
  have linked : t.mem.read64 (t.sp + 8#64) = continuation s := by rw [sp]; exact p0.2
  have restored : (returnState t).sp = s.sp := by
    change t.sp + 192#64 = _
    rw [sp]
    exact BitVec.sub_add_cancel _ _
  exact ⟨walk, linked, restored, ⟨s19, s20, s21, s22, s23, s24, s29, linked⟩, rfl⟩

theorem nonSendBranch {table socket kind s} (entry : Entry table socket (.other kind) s) :
    (pBranch s).pc = sitePC s.pc 35 := by
  have notSend : kind.toBitVec ≠ 1#64 := by
    intro h
    exact entry.wellFormed (UInt64.toBitVec_inj.mp h)
  change (if (p15 s).readReg64 (.gpr 10) = 1#64 then _ else _) = _
  rw [kindRead entry, entry.actionEncoding, if_neg notSend]

def eventWriteTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 35, none, some ((eventStorage s).base + 16, 8)⟩]

def callerTrace (s : State) := setupTrace s ++ preambleTrace s

theorem callerWalk {table socket act s} (entry : Entry table socket act s) (c : Completion) :
    Replay c s.pc (continuation s) s (callerTrace s) [] (pBranch s) :=
  (setup entry c).append (preamble entry c)

structure Outcome (s t : State) (c : Completion) (trace : List Observation)
    (sent : List SendEffect) (event : SentEvent) : Prop where
  walk : Finished c s t trace sent
  memory : MemoryFrame s t
  registers : abiRegisters s t
  stack : t.sp = s.sp
  status : t.readReg64 .x0 = 0#64
  live : t.status = .Running
  ambient : Ambient s t
  output : encodeEvent s t event

theorem finishOutcome {table socket act s t trace sent} (entry : Entry table socket act s)
    (c : Completion) (event : SentEvent) (walk : Replay c s.pc (continuation s) s trace sent t)
    (stable : MemoryFrame s t) (saved : Saved s t) (running : t.status = .Running)
    (sp : t.sp = (frame s).base) (pc : t.pc = sitePC s.pc 36) (ambient : Ambient s t)
    (output : encodeEvent s t event) :
    Outcome s (returnState t) c (trace ++ epilogueTrace s) sent event := by
  obtain ⟨leave, stop, stack, callee, status⟩ := restoreProperties entry c stable saved running sp pc
  have full := walk.append leave
  rw [List.append_nil] at full
  exact ⟨⟨full, stop⟩, stable, callee, stack, status, running, ambient.transfer ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, output⟩

theorem nonSendOutcome {table socket kind s} (entry : Entry table socket (.other kind) s)
    (c : Completion) :
    Outcome s (returnState (eventAt s 36 16 22 (pBranch s))) c
      ((callerTrace s ++ eventWriteTrace s) ++ epilogueTrace s) [] {error := 22} := by
  have stored : Replay c s.pc (continuation s) (pBranch s) (eventWriteTrace s) []
      (eventAt s 36 16 22 (pBranch s)) :=
    writeStatus entry c (preambleFrame entry) entry.running (nonSendBranch entry) rfl 22 rfl
  exact finishOutcome entry c _ ((callerWalk entry c).append stored)
    (eventFrame entry (preambleFrame entry) 36 16 22 (by decide))
    (eventSaved entry (preambleSaved entry) 36 16 22 (by decide))
    entry.running rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (writtenEvent entry (preambleEvent entry) 22)


abbrev ChildDone (s : State) (events : List Discv5.ShellSockaddr.ARM64.Observation) (t : State) :=
  Discv5.ShellSockaddr.ARM64.Completed .linux (childBase s.pc) (childReturn s.pc) (atChild s) events t

theorem childAmbient {table socket dest payload s t events}
    (entry : Entry table socket (.send dest payload) s) (done : ChildDone s events t) : Ambient s t := by
  have childFrame :=  ARM64.Linux.discv5_shell_sockaddr.equal.effects _ _ _ (childEntry entry) done
  have abi := ARM64.Linux.discv5_shell_sockaddr.equal.abi _ _ _ (childEntry entry) done
  have ambient : ambientState t = ambientState s :=
    congrArg (fun u : State => u.writeReg64 .sp 0) childFrame
  refine ⟨ambient, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact abi.2.2.2 18 (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact abi.2.2.2 25 (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact abi.2.2.2 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact abi.2.2.2 27 (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact abi.2.2.2 28 (by decide) (by decide) (by decide) (by decide) (by decide)

def throughChild (s : State) (events : List Discv5.ShellSockaddr.ARM64.Observation) : List Observation :=
  ((callerTrace s ++ childCallTrace s) ++ events.map Observation.child) ++ familyCheckTrace s

theorem childWalk {table socket dest payload s t events} (entry : Entry table socket (.send dest payload) s)
    (c : Completion) (done : ChildDone s events t) :
    Replay c s.pc (continuation s) s (throughChild s events) [] (bBranch s t) := by
  have away : (atChild s).pc ≠ continuation s := by
    intro h
    apply entry.returnOutside.2
    rw [← h]
    have ok := Discv5.Bucket.ARM64.offset_in entry.childCodeValid (i := 0)
      (by change 0 < 148; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at ok
    exact ok
  have go : Replay c s.pc (continuation s) (atChild s) (events.map Observation.child) [] t := by
    simpa only [List.append_nil] using (Replay.child (c := c) rfl away done (.done t))
  exact (((callerWalk entry c).append (walkToChild entry c)).append go).append
    (familyCheck entry c (childValues entry done) (afterChildFrame entry done))

theorem familyRejectOutcome {table socket dest payload s t events}
    (entry : Entry table socket (.send dest payload) s) (c : Completion) (done : ChildDone s events t)
    (empty : (sockaddr .linux socket.family dest).length = 0) :
    Outcome s (returnState (eventAt s 36 16 97 (bBranch s t))) c
      ((throughChild s events ++ eventWriteTrace s) ++ epilogueTrace s) [] {error := 97} := by
  have status := (childDestination entry done).1
  rw [empty] at status
  have at35 : (bBranch s t).pc = sitePC s.pc 35 := by
    change (if t.readReg64 .x0 = 0#64 then _ else _) = _
    rw [if_pos (show t.readReg64 .x0 = 0#64 from status)]
  have v := childValues entry done
  have stable := afterChildFrame entry done
  have saved := afterChildSaved entry done
  have store : Replay c s.pc (continuation s) (bBranch s t) (eventWriteTrace s) []
      (eventAt s 36 16 97 (bBranch s t)) :=
    writeStatus entry c (t := bBranch s t) stable v.live at35 v.event 97 rfl
  exact finishOutcome entry c _ ((childWalk entry c done).append store)
    (eventFrame entry stable 36 16 97 (by decide)) (eventSaved entry saved 36 16 97 (by decide))
    v.live v.sp rfl ((childAmbient entry (t := t) done).transfer ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (writtenEvent entry (childEvent entry (t := t) done) 97)

def callTrace (socket : Socket) (s : State) (n length : Nat) :=
  syscallSetupTrace s ++ [.send (sitePC s.pc 30) (nativeCall socket s n length),
    .ordinary ⟨sitePC s.pc 31, none, none⟩]

def retainedCall (socket : Socket) (dest : UDPEndpoint) (payload : List UInt8) (s : State) (c : Completion) :
    SendEffect :=
  let outcome := sockaddr .linux socket.family dest
  ⟨nativeCall socket s payload.length outcome.length, payload, (List.range outcome.length).map outcome.byte, c⟩

theorem issueWalk {table socket dest payload s t events}
    (entry : Entry table socket (.send dest payload) s) (c : Completion) (done : ChildDone s events t)
    (present : (sockaddr .linux socket.family dest).length ≠ 0) :
    Replay c s.pc (continuation s) s
      (throughChild s events ++ callTrace socket s payload.length (sockaddr .linux socket.family dest).length)
      [retainedCall socket dest payload s c] (checkReply s t c) := by
  have status := (childDestination entry done).1
  have nonempty : t.readReg64 .x0 ≠ 0#64 := by
    intro zero
    rw [zero] at status
    have equality := congrArg BitVec.toNat status
    rw [show (0#64).toNat = 0 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (layoutBound socket dest) (by decide : 32 < 2 ^ 64))] at equality
    exact present equality.symm
  have stable := afterChildFrame entry done
  have v := childValues entry done
  have prepare := syscallSetup entry c v stable nonempty
  have issue := retireSyscall entry c done
  have judge := retireCheckReply entry c stable v.live
  have walk := (childWalk entry c done).append (prepare.append (issue.append judge))
  exact walk

def acceptedTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 32, none, none⟩, .ordinary ⟨sitePC s.pc 33, none, none⟩]

def failedTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 32, none, none⟩, .ordinary ⟨sitePC s.pc 34, none, none⟩] ++ eventWriteTrace s

def issuedTrace (socket : Socket) (dest : UDPEndpoint) (payload : List UInt8) (s : State)
    (events : List Discv5.ShellSockaddr.ARM64.Observation) (c : Completion) : List Observation :=
  ((throughChild s events ++ callTrace socket s payload.length (sockaddr .linux socket.family dest).length) ++
    (match c with | .accepted _ => acceptedTrace s | .rejected _ => failedTrace s)) ++ epilogueTrace s

theorem acceptOutcome {table socket dest payload s t events}
    (entry : Entry table socket (.send dest payload) s) (count : Nat) (done : ChildDone s events t)
    (present : (sockaddr .linux socket.family dest).length ≠ 0) (accepted : count ≤ payload.length) :
    Outcome s (returnState (checkedReply s t (.accepted count) 36)) (.accepted count)
      (issuedTrace socket dest payload s events (.accepted count))
      [retainedCall socket dest payload s (.accepted count)] {} := by
  have stable := afterChildFrame entry done
  have saved := afterChildSaved entry done
  have v := childValues entry done
  have decideReply := retireAccept entry count (Nat.le_trans accepted entry.wellFormed.2) stable v.live
  have walk := (issueWalk entry (.accepted count) done present).append decideReply
  rw [List.append_nil] at walk
  exact finishOutcome entry (.accepted count) _ walk stable saved v.live v.sp rfl ((childAmbient entry (t := t) done).transfer ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (childEvent entry (t := t) done)

private theorem recoveryWord (errno : UInt32) :
    -(reply (.rejected errno)) = (Completion.error (.rejected errno)).toBitVec := by
  change -(-errno.toBitVec.zeroExtend 64) = (UInt64.ofNat errno.toNat).toBitVec
  rw [BitVec.neg_neg]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend]

theorem rejectOutcome {table socket dest payload s t events}
    (entry : Entry table socket (.send dest payload) s) (errno : UInt32) (done : ChildDone s events t)
    (present : (sockaddr .linux socket.family dest).length ≠ 0) (positive : 0 < errno.toNat)
    (bound : errno.toNat ≤ 4095) :
    let c := Completion.rejected errno
    Outcome s (returnState (eventAt s 36 16 c.error.toBitVec (normalizedError s t c))) c
      (issuedTrace socket dest payload s events c) [retainedCall socket dest payload s c] {error := c.error} := by
  intro c
  have stable := afterChildFrame entry done
  have saved := afterChildSaved entry done
  have v := childValues entry done
  have decideReply := retireReject entry errno positive bound stable v.live
  have stored : Replay c s.pc (continuation s) (normalizedError s t c) (eventWriteTrace s) []
      (eventAt s 36 16 c.error.toBitVec (normalizedError s t c)) :=
    writeStatus entry c (t := normalizedError s t c) stable v.live rfl v.event _ (recoveryWord errno)
  have walk := (issueWalk entry c done present).append (decideReply.append stored)
  rw [List.append_nil] at walk
  exact finishOutcome entry c _ walk
    (eventFrame entry stable 36 16 _ (by decide))
    (eventSaved entry saved 36 16 _ (by decide)) v.live v.sp rfl ((childAmbient entry (t := t) done).transfer ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (writtenEvent entry (t := normalizedError s t c) (childEvent entry (t := t) done) c.error)

end Discv5.ShellSend.ARM64.Linux
