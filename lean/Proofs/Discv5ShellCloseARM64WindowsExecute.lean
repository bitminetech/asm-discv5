import Proofs.Discv5ShellCloseARM64WindowsPublish

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Lifecycle Request Completion)
open Discv5.ShellClose.Linux (closed)
open Discv5.ShellNow.ARM64.System (sitePC site_succ saved)
open Discv5.Copy.ARM64 (canRead_split)

set_option maxRecDepth 7500
set_option maxHeartbeats 1000000

private abbrev CloseContext := Discv5.ShellClose.Windows.Context

def publicStartupCheck (base ptr : Address) : List Observation :=
  [atSite base 16 (some (ptr + 16, 8)), atSite base 17]

def publicCleanup (base sp ptr : Address) (targets : ImportTargets) (result : BitVec 32) : List Observation :=
  publicCall base targets .startup .cleanup ++ [atSite base 19] ++
    (if result = 0 then publicRelease base ptr else publicStartupUnknown base ptr) ++ publicExit base sp

def publicSocket (base sp ptr handle : Address) (targets : ImportTargets)
    (closeResult cleanupResult : BitVec 32) : List Observation :=
  publicCall base targets .socket (.closeSocket handle) ++ [atSite base 13] ++
    (if closeResult = 0 then
      [atSite base 14, atSite base 15 none (some (ptr, 8))] ++ publicStartupCheck base ptr ++
        publicCleanup base sp ptr targets cleanupResult
    else publicSocketUnknown base ptr ++ publicExit base sp)

def publicExecution (base sp ptr : Address) (c : CloseContext) (targets : ImportTargets)
    (closeResult cleanupResult : BitVec 32) : List Observation :=
  entryTrace base sp ptr ++
    (if c.life = .socketUnknown ∨ c.life = .startupUnknown then publicExit base sp else
      publicHandle base ptr ++
        (if c.slot = closed then
          publicStartupCheck base ptr ++
            (if c.life = .started then publicCleanup base sp ptr targets cleanupResult else publicExit base sp)
        else publicSocket base sp ptr c.slot targets closeResult cleanupResult))

private theorem teardownStartup {targets : ImportTargets} {c old : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (address : u.readReg64 (.gpr 19) = (context s).base)
    (encoded : contextEncoded (context s).base u old)
    (pc : u.pc = callSite s.pc .startup) :
    ∃ trace v,
      CertifiedReplay s targets replies u trace [(.cleanup, replies.cleanup.completion)] v ∧
      Returned s v {old with life := cleanupOutcome replies.cleanup.completion} ∧ trace.length ≤ 15 ∧
      trace = publicCleanup s.pc s.sp (context s).base targets replies.cleanup.completion.result := by
  let returned := afterCall s.pc .startup targets replies u
  have call := executeCall (replies := replies) entry rest.writes .startup rest.running pc
  have setup : Restoring s returned := ⟨rest.writes, rest.saved, rest.sp, rest.running, rest.preserved.native _ _ _ _⟩
  have same : returned.readReg64 (.gpr 19) = (context s).base := address
  have field : contextEncoded (context s).base returned old := encoded
  have resume : returned.pc = sitePC s.pc 19 := callReturnPC s.pc .startup targets replies u
  let branched := if replies.cleanup.completion.result = 0 then returned.advancePC
    else returned.setPC (returned.pc + 24)
  have effect : (program s.pc).evalInst instructions[19]! returned = branched :=
    cleanupCompletionBranch s.pc _ replies.cleanup
  have tested := executeMain (replies := replies) entry setup.writes ⟨19, by decide⟩ resume setup.running effect
  by_cases ok : replies.cleanup.completion.result = 0
  · have eq : branched = returned.advancePC := if_pos ok
    rw [eq] at tested
    have at20 : returned.advancePC.pc = sitePC s.pc 20 := by
      change returned.pc + 4#64 = _
      rw [resume, site_succ]
    have ready : Restoring s returned.advancePC := ⟨setup.writes, setup.saved, setup.sp, setup.running, setup.preserved.setPC _⟩
    obtain ⟨_, mid, published, state, next, finalCtx, publishedLength, publicMarker⟩ :=
      publishReleased (replies := replies) entry ready same field at20
    obtain ⟨_, v, tail, result, tailLength, publicTail⟩ := zeroAndReturn (replies := replies) entry state next finalCtx
    refine ⟨_, v, call.append (tested.append (published.append tail)),
      by simpa only [cleanupOutcome, Discv5.ShellClose.Windows.cleanupOutcome, if_pos ok] using result, by simp [List.length_append, callTrace, thunkTrace, tailLength]; omega, ?_⟩
    have testObs : observe returned instructions[19]! = atSite s.pc 19 := by
      change (⟨returned.pc, none, none, none⟩ : Observation) = _
      rw [resume]
      rfl
    rw [publicCleanup, if_pos ok, callPublic pc .cleanup rfl, testObs, publicMarker, publicTail]
    simp [List.append_assoc]
  · have eq : branched = returned.setPC (returned.pc + 24) := if_neg ok
    rw [eq] at tested
    let failed := returned.setPC (returned.pc + 24)
    have at25 : failed.pc = sitePC s.pc 25 := by
      change returned.pc + 24#64 = _
      rw [resume]
      simp only [sitePC, BitVec.add_assoc]
      rfl
    have ready : Restoring s failed := ⟨setup.writes, setup.saved, setup.sp, setup.running, setup.preserved.setPC _⟩
    obtain ⟨_, mid, published, state, next, finalCtx, publishedLength, publicMarker⟩ :=
      publishStartupUnknown (replies := replies) entry ready same field at25
    obtain ⟨_, v, tail, result, tailLength, publicTail⟩ := zeroAndReturn (replies := replies) entry state next finalCtx
    refine ⟨_, v, call.append (tested.append (published.append tail)),
      by simpa only [cleanupOutcome, Discv5.ShellClose.Windows.cleanupOutcome, if_neg ok] using result, by simp [List.length_append, callTrace, thunkTrace, tailLength]; omega, ?_⟩
    have testObs : observe returned instructions[19]! = atSite s.pc 19 := by
      change (⟨returned.pc, none, none, none⟩ : Observation) = _
      rw [resume]
      rfl
    rw [publicCleanup, if_neg ok, callPublic pc .cleanup rfl, testObs, publicMarker, publicTail]
    simp [List.append_assoc]

private theorem activeStartup {targets : ImportTargets} {c old : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (address : u.readReg64 (.gpr 19) = (context s).base)
    (encoded : contextEncoded (context s).base u old) (life : old.life = .started)
    (pc : u.pc = sitePC s.pc 16) :
    ∃ trace v,
      CertifiedReplay s targets replies u trace [(.cleanup, replies.cleanup.completion)] v ∧
      Returned s v {old with life := cleanupOutcome replies.cleanup.completion} ∧ trace.length ≤ 17 ∧
      trace = publicStartupCheck s.pc (context s).base ++
        publicCleanup s.pc s.sp (context s).base targets replies.cleanup.completion.result := by
  let mid := (u.writeReg64 (.gpr 9) 1).setPC (sitePC s.pc 17)
  have addr : u.readReg64 (.gpr 19) + 16 = (context s).base + 16 := congrArg (· + 16) address
  have canRead : u.mem.canRead (u.readReg64 (.gpr 19) + 16) 8 = true := by
    rw [addr]
    have grant := entry.contextReadable
    change s.mem.canRead (context s).base 64 = true at grant
    rw [show 64 = 16 + (8 + 40) by decide, canRead_split, canRead_split] at grant
    exact rest.writes.2.2 _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grant).2).1
  have load : (program s.pc).evalInst instructions[16]! u = mid := by
    have effect : (program s.pc).evalInst instructions[16]! u =
        (u.writeReg64 (.gpr 9) (u.mem.read64 (u.readReg64 (.gpr 19) + 16))).advancePC :=
      Discv5.Action.ARM64.load_gpr s.pc u 9 19 16 canRead
    rw [effect, addr, encoded.2, life]
    change (u.writeReg64 (.gpr 9) 1).setPC (u.pc + 4#64) = _
    rw [pc, site_succ]
  have first := executeMain (replies := replies) entry rest.writes ⟨16, by decide⟩ pc rest.running load
  let ready := mid.setPC (sitePC s.pc 18)
  have skip : (program s.pc).evalInst instructions[17]! mid = ready := by
    change mid.setPC (sitePC s.pc 17 + 4#64) = _
    rw [site_succ]
  have second := executeMain (replies := replies) (u := mid) entry rest.writes ⟨17, by decide⟩ rfl rest.running skip
  have readyRest : Restoring s ready := ⟨rest.writes, rest.saved, rest.sp, rest.running, ((rest.preserved.write (r := 9) (by decide) _).setPC _).setPC _⟩
  have still : ready.readReg64 (.gpr 19) = (context s).base := address
  obtain ⟨_, v, tail, result, tailLength, publicTail⟩ := teardownStartup (replies := replies) entry readyRest still encoded rfl
  refine ⟨_, v, first.append (second.append tail), result, by simp; omega, ?_⟩
  have loadObs : observe u instructions[16]! = atSite s.pc 16 (some ((context s).base + 16, 8)) := by
    change (⟨u.pc, some (u.readReg64 (.gpr 19) + 16, 8), none, none⟩ : Observation) = _
    rw [pc, address]
    rfl
  have skipObs : observe mid instructions[17]! = atSite s.pc 17 := rfl
  rw [publicStartupCheck, loadObs, skipObs, publicTail]
  rfl


private theorem inactiveStartup {targets : ImportTargets} {c old : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (address : u.readReg64 (.gpr 19) = (context s).base)
    (encoded : contextEncoded (context s).base u old) (life : old.life = .released)
    (pc : u.pc = sitePC s.pc 16) :
    ∃ trace v, CertifiedReplay s targets replies u trace [] v ∧ Returned s v old ∧ trace.length ≤ 8 ∧
      trace = publicStartupCheck s.pc (context s).base ++ publicExit s.pc s.sp := by
  let mid := (u.writeReg64 (.gpr 9) 0).setPC (sitePC s.pc 17)
  have addr : u.readReg64 (.gpr 19) + 16 = (context s).base + 16 := congrArg (· + 16) address
  have canRead : u.mem.canRead (u.readReg64 (.gpr 19) + 16) 8 = true := by
    rw [addr]
    have grant := entry.contextReadable
    change s.mem.canRead (context s).base 64 = true at grant
    rw [show 64 = 16 + (8 + 40) by decide, canRead_split, canRead_split] at grant
    exact rest.writes.2.2 _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grant).2).1
  have load : (program s.pc).evalInst instructions[16]! u = mid := by
    have effect : (program s.pc).evalInst instructions[16]! u =
        (u.writeReg64 (.gpr 9) (u.mem.read64 (u.readReg64 (.gpr 19) + 16))).advancePC :=
      Discv5.Action.ARM64.load_gpr s.pc u 9 19 16 canRead
    rw [effect, addr, encoded.2, life]
    change (u.writeReg64 (.gpr 9) 0).setPC (u.pc + 4#64) = _
    rw [pc, site_succ]
  have first := executeMain (replies := replies) entry rest.writes ⟨16, by decide⟩ pc rest.running load
  let ready := mid.setPC (sitePC s.pc 27)
  have skip : (program s.pc).evalInst instructions[17]! mid = ready := by
    change mid.setPC (sitePC s.pc 17 + 40#64) = _
    simp only [ready, sitePC, BitVec.add_assoc]
    rfl
  have second := executeMain (replies := replies) (u := mid) entry rest.writes ⟨17, by decide⟩ rfl rest.running skip
  have readyRest : Restoring s ready := ⟨rest.writes, rest.saved, rest.sp, rest.running, ((rest.preserved.write (r := 9) (by decide) _).setPC _).setPC _⟩
  obtain ⟨_, v, tail, result, tailLength, publicTail⟩ := zeroAndReturn (replies := replies) entry readyRest rfl encoded
  refine ⟨_, v, first.append (second.append tail), result, by simp; omega, ?_⟩
  have loadObs : observe u instructions[16]! = atSite s.pc 16 (some ((context s).base + 16, 8)) := by
    change (⟨u.pc, some (u.readReg64 (.gpr 19) + 16, 8), none, none⟩ : Observation) = _
    rw [pc, address]
    rfl
  have skipObs : observe mid instructions[17]! = atSite s.pc 17 := rfl
  rw [publicStartupCheck, loadObs, skipObs, publicTail]
  rfl

abbrev activeEffects (handle : Address) (replies : Replies) :=
  Discv5.ShellClose.Windows.activeEffects handle replies.close.completion replies.cleanup.completion

abbrev activeOutcome (c : CloseContext) (replies : Replies) :=
  Discv5.ShellClose.Windows.activeOutcome c replies.close.completion replies.cleanup.completion

private theorem teardownSocket {targets : ImportTargets} {c old : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (address : u.readReg64 (.gpr 19) = (context s).base)
    (handle : u.readReg64 .x0 = old.slot)
    (encoded : contextEncoded (context s).base u old) (life : old.life = .started)
    (pc : u.pc = callSite s.pc .socket) :
    ∃ trace v, CertifiedReplay s targets replies u trace (activeEffects old.slot replies) v ∧
      Returned s v (activeOutcome old replies) ∧ trace.length ≤ 25 ∧
      trace = publicSocket s.pc s.sp (context s).base old.slot targets
        replies.close.completion.result replies.cleanup.completion.result := by
  let returned := afterCall s.pc .socket targets replies u
  have invoke := executeCall (replies := replies) entry rest.writes .socket rest.running pc
  have call : CertifiedReplay s targets replies u (callTrace s.pc .socket targets u)
      [(.closeSocket old.slot, replies.close.completion)] returned := by
    simpa only [issued, replyFor, handle] using invoke
  have setup : Restoring s returned := ⟨rest.writes, rest.saved, rest.sp, rest.running, rest.preserved.native _ _ _ _⟩
  have same : returned.readReg64 (.gpr 19) = (context s).base := address
  have field : contextEncoded (context s).base returned old := encoded
  have resume : returned.pc = sitePC s.pc 13 := callReturnPC s.pc .socket targets replies u
  let branched := if replies.close.completion.result = 0 then returned.advancePC
    else returned.setPC (returned.pc + 36)
  have effect : (program s.pc).evalInst instructions[13]! returned = branched :=
    closeCompletionBranch s.pc _ replies.close
  have tested := executeMain (replies := replies) entry setup.writes ⟨13, by decide⟩ resume setup.running effect
  by_cases ok : replies.close.completion.result = 0
  · have eq : branched = returned.advancePC := if_pos ok
    rw [eq] at tested
    let passed := returned.advancePC
    have at14 : passed.pc = sitePC s.pc 14 := by
      change returned.pc + 4#64 = _
      rw [resume, site_succ]
    let mid := (passed.writeReg64 (.gpr 9) closed).setPC (sitePC s.pc 15)
    have step : (program s.pc).evalInst instructions[14]! passed = mid := by
      change (passed.writeReg64 (.gpr 9) closed).setPC (passed.pc + 4#64) = _
      rw [at14, site_succ]
    have armed := executeMain (replies := replies) (u := passed) entry setup.writes ⟨14, by decide⟩ at14 setup.running step
    have midRest : Restoring s mid := ⟨setup.writes, setup.saved, setup.sp, setup.running, (setup.preserved.advance.write (r := 9) (by decide) _).setPC _⟩
    have addr : mid.readReg64 (.gpr 19) + 0 = (socketField s).base := by
      change returned.readReg64 (.gpr 19) + 0#64 = _
      rw [BitVec.add_zero, same]
      rfl
    let wrote := storeField mid (socketField s) closed
    have store : CertifiedReplay s targets replies mid [observe mid instructions[15]!] [] wrote :=
      executeStore entry midRest ⟨15, by decide⟩ 9 0 (Or.inl rfl) rfl (by decide +kernel) addr
    have wroteRest := storeRestoring entry midRest (Or.inl rfl) closed
    have wroteCtx := socketWriteEncoding s mid old closed field
    have wrotePC : wrote.pc = sitePC s.pc 16 := site_succ s.pc 15
    have wroteAddr : wrote.readReg64 (.gpr 19) = (context s).base := same
    obtain ⟨_, v, tail, result, tailLength, publicTail⟩ := activeStartup (replies := replies)
      entry wroteRest wroteAddr wroteCtx life wrotePC
    rw [activeEffects, Discv5.ShellClose.Windows.activeEffects, if_pos ok, activeOutcome, Discv5.ShellClose.Windows.activeOutcome, if_pos ok]
    refine ⟨_, v, call.append (tested.append (armed.append (store.append tail))), result, by simp [callTrace, thunkTrace]; omega, ?_⟩
    have testObs : observe returned instructions[13]! = atSite s.pc 13 := by
      change (⟨returned.pc, none, none, none⟩ : Observation) = _
      rw [resume]
      rfl
    have armObs : observe passed instructions[14]! = atSite s.pc 14 := by
      change (⟨passed.pc, none, none, none⟩ : Observation) = _
      rw [at14]
      rfl
    have storeObs : observe mid instructions[15]! = atSite s.pc 15 none (some ((context s).base, 8)) := by
      change (⟨sitePC s.pc 15, none, some (mid.readReg64 (.gpr 19) + 0, 8), none⟩ : Observation) = _
      rw [addr]
      rfl
    rw [publicSocket, if_pos ok, callPublic pc (.closeSocket old.slot) (congrArg Request.closeSocket handle), testObs, armObs, storeObs, publicTail]
    simp [List.append_assoc]
  · have eq : branched = returned.setPC (returned.pc + 36) := if_neg ok
    rw [eq] at tested
    let failed := returned.setPC (returned.pc + 36)
    have at22 : failed.pc = sitePC s.pc 22 := by
      change returned.pc + 36#64 = _
      rw [resume]
      simp only [sitePC, BitVec.add_assoc]
      rfl
    have ready : Restoring s failed := ⟨setup.writes, setup.saved, setup.sp, setup.running, setup.preserved.setPC _⟩
    obtain ⟨_, mid, published, state, next, finalCtx, publishedLength, publicMarker⟩ :=
      publishSocketUnknown (replies := replies) entry ready same field at22
    obtain ⟨_, v, tail, result, tailLength, publicTail⟩ := zeroAndReturn (replies := replies) entry state next finalCtx
    rw [activeEffects, Discv5.ShellClose.Windows.activeEffects, if_neg ok, activeOutcome, Discv5.ShellClose.Windows.activeOutcome, if_neg ok]
    refine ⟨_, v, call.append (tested.append (published.append tail)), result, by simp [List.length_append, callTrace, thunkTrace, tailLength]; omega, ?_⟩
    have testObs : observe returned instructions[13]! = atSite s.pc 13 := by
      change (⟨returned.pc, none, none, none⟩ : Observation) = _
      rw [resume]
      rfl
    rw [publicSocket, if_neg ok, callPublic pc (.closeSocket old.slot) (congrArg Request.closeSocket handle), testObs, publicMarker, publicTail]
    simp [List.append_assoc]


abbrev expectedEffects (c : CloseContext) (replies : Replies) :=
  Discv5.ShellClose.Windows.expectedEffects c replies.close.completion replies.cleanup.completion

abbrev expectedContext (c : CloseContext) (replies : Replies) :=
  Discv5.ShellClose.Windows.expectedContext c replies.close.completion replies.cleanup.completion

private theorem handleMemory {targets : ImportTargets} {c : CloseContext} {s : State}
    (entry : Entry targets c s) : contextEncoded (context s).base (handleSelected s c) c := by
  change (saved s 4).mem.read64 (context s).base = c.slot ∧
    (saved s 4).mem.read64 ((context s).base + 16) = c.life.encoding
  have first : (saved s 4).mem.read64 (context s).base = s.mem.read64 (context s).base := by
    simpa only [BitVec.add_zero] using originalContextWord entry 0 (by decide)
  exact ⟨first.trans entry.contextValue.1, (originalContextWord entry 16 (by decide)).trans entry.contextValue.2⟩

theorem execute {targets : ImportTargets} {c : CloseContext} {replies : Replies} {s : State}
    (entry : Entry targets c s) :
    ∃ trace final, CertifiedReplay s targets replies s trace (expectedEffects c replies) final ∧
      Returned s final (expectedContext c replies) ∧ trace.length ≤ 37 ∧
      trace = publicExecution s.pc s.sp (context s).base c targets
        replies.close.completion.result replies.cleanup.completion.result := by
  by_cases unresolved : c.life = .socketUnknown ∨ c.life = .startupUnknown
  · have inactive : c.life ≠ .started := by
      intro active
      rcases unresolved with h | h <;> rw [active] at h <;> contradiction
    obtain ⟨trace, final, replay, returned, length, publicTrace⟩ := noRetry (replies := replies) entry unresolved
    simpa only [expectedEffects, Discv5.ShellClose.Windows.expectedEffects, expectedContext,
      Discv5.ShellClose.Windows.expectedContext, if_neg inactive] using
      (show ∃ trace final, CertifiedReplay s targets replies s trace [] final ∧ Returned s final c ∧ trace.length ≤ 37 ∧ trace = publicExecution s.pc s.sp (context s).base c targets
        replies.close.completion.result replies.cleanup.completion.result from
        ⟨trace, final, replay, returned, by omega, by rw [publicExecution, if_pos unresolved]; exact publicTrace⟩)
  · have active : c.life = .released ∨ c.life = .started := by
      cases life : c.life
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (unresolved (Or.inl life))
      · exact False.elim (unresolved (Or.inr life))
    have loadLife : lifeSite c.life = 9 := by rcases active with h | h <;> rw [h] <;> decide
    have front := (prologue (replies := replies) entry).append
      ((selectLifecycle (replies := replies) entry).append (selectHandle (replies := replies) entry loadLife))
    let u := handleSelected s c
    have rest : Restoring s u :=
      ⟨savedWrites s 4 (by decide), fun _ _ => rfl, rfl, entry.live, Preserved.handleSelection s c⟩
    have encoded : contextEncoded (context s).base u c := handleMemory entry
    have address : u.readReg64 (.gpr 19) = (context s).base := rfl
    rcases active with inactive | active
    · have sent : c.slot = closed := by
        have valid := entry.lifecycle
        unfold CloseContext Discv5.ShellClose.Windows.Context.Valid at valid
        simpa only [inactive] using valid
      have pc : u.pc = sitePC s.pc 16 := congrArg (sitePC s.pc) (if_pos sent)
      obtain ⟨_, final, tail, result, tailLength, publicTail⟩ := inactiveStartup (replies := replies)
        entry rest address encoded inactive pc
      have different : c.life ≠ .started := by simp [inactive]
      rw [expectedEffects, Discv5.ShellClose.Windows.expectedEffects, expectedContext, Discv5.ShellClose.Windows.expectedContext, if_neg different, if_neg different]
      refine ⟨_, final, front.append tail, result, by simp [prologueTrace, lifecycleTrace, handleTrace]; omega, ?_⟩
      rw [publicExecution, if_neg unresolved, if_pos sent, if_neg different, ← List.append_assoc, entryPublic, handlePublic s c loadLife, publicTail]
      simp [List.append_assoc]
    · by_cases absent : c.slot = closed
      · have pc : u.pc = sitePC s.pc 16 := congrArg (sitePC s.pc) (if_pos absent)
        obtain ⟨_, final, tail, result, tailLength, publicTail⟩ := activeStartup (replies := replies)
          entry rest address encoded active pc
        simp only [expectedEffects, Discv5.ShellClose.Windows.expectedEffects, expectedContext, Discv5.ShellClose.Windows.expectedContext, active, if_true, absent]
        refine ⟨_, final, front.append tail, (by simpa only [absent] using result), by simp [prologueTrace, lifecycleTrace, handleTrace]; omega, ?_⟩
        rw [publicExecution, if_neg unresolved, if_pos absent, active, if_pos rfl, ← List.append_assoc, entryPublic, handlePublic s c loadLife, publicTail]
        simp [List.append_assoc]
      · have pc : u.pc = callSite s.pc .socket := congrArg (sitePC s.pc) (if_neg absent)
        have handle : u.readReg64 .x0 = c.slot := rfl
        obtain ⟨_, final, tail, result, tailLength, publicTail⟩ := teardownSocket (replies := replies)
          entry rest address handle encoded active pc
        simp only [expectedEffects, Discv5.ShellClose.Windows.expectedEffects, expectedContext, Discv5.ShellClose.Windows.expectedContext, active, if_true, if_neg absent]
        refine ⟨_, final, front.append tail, result, by simp [prologueTrace, lifecycleTrace, handleTrace]; omega, ?_⟩
        rw [publicExecution, if_neg unresolved, if_neg absent, ← List.append_assoc, entryPublic, handlePublic s c loadLife, publicTail]
        simp [List.append_assoc]

end Discv5.ShellClose.ARM64.Windows
