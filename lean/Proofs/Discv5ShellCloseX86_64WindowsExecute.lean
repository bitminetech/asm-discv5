import Proofs.Discv5ShellCloseX86_64WindowsResult

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Completion Request Lifecycle Authority ResourceState Run
  reference referenceExists expectedEffects expectedContext activeEffects activeOutcome)
open Discv5.ShellClose.Linux (closed Socket)
open Discv5.ShellClose.X86_64.MacOS (Writes)
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 5500
set_option maxHeartbeats 1600000

def publicStartupCheck (base ptr : Val) : List Observation :=
  [atSite base (wrap 17) (some (ptr + 16, 8)), atSite base (wrap 18)]

def publicCleanup (base sp ptr : Val) (targets : ImportTargets)
    (status : BitVec 32) (homes : List (Fin 32)) : List Observation :=
  publicCall base sp targets .startup homes .cleanup ++ publicResult base .startup ++
    publicMarker base ptr (if status = 0 then .released else .startupUnknown) ++ publicExit base sp

def publicStartup (base sp ptr : Val) (targets : ImportTargets) (life : Lifecycle)
    (status : BitVec 32) (homes : List (Fin 32)) : List Observation :=
  publicStartupCheck base ptr ++
    if life = .started then publicCleanup base sp ptr targets status homes else publicExit base sp

def publicSocket (base sp ptr handle : Val) (targets : ImportTargets)
    (socketStatus startupStatus : BitVec 32) (socketHomes startupHomes : List (Fin 32)) : List Observation :=
  publicCall base sp targets .socket socketHomes (.closeSocket handle) ++ publicResult base .socket ++
    (if socketStatus = 0 then [atSite base (wrap 16) none (some (ptr, 8))] ++
        publicStartup base sp ptr targets .started startupStatus startupHomes
     else publicMarker base ptr .socketUnknown ++ publicExit base sp)

def publicExecution (base sp ptr : Val) (c : Context) (targets : ImportTargets)
    (socketStatus startupStatus : BitVec 32) (socketHomes startupHomes : List (Fin 32)) : List Observation :=
  publicEntry base sp ptr ++
    (if c.life = .socketUnknown ∨ c.life = .startupUnknown then publicExit base sp else
      publicHandle base ptr ++
      (if c.slot = closed then publicStartup base sp ptr targets c.life startupStatus startupHomes
       else publicSocket base sp ptr c.slot targets socketStatus startupStatus socketHomes startupHomes))

private theorem teardownStartup {g : Grants} {targets : ImportTargets} {c old : Context}
    {replies : Replies} {s u : Cpu} (entry : Entry g targets c s) (live : u.ms = none)
    (written : Writes (allowedWrites s) s.mem u.mem) (sp : u.regs.rsp = spillAddress s 11)
    (rbx : u.regs.rbx = (context s).base) (encoded : contextEncoded (context s).base u old)
    (pc : u.rip = (wrap 19).pc s.rip) (saved : SavedSpills s u) :
    ∃ trace final, CertifiedReplay s targets replies u trace [(.cleanup, replies.cleanup.completion)] final ∧
      Returned s final {old with life := cleanupOutcome replies.cleanup.completion} ∧ trace.length ≤ 16 ∧ trace = publicCleanup s.rip s.regs.rsp (context s).base targets
        replies.cleanup.completion.result (replies.cleanup.homeWrites.map Prod.fst) := by
  have call := executeCall (replies := replies) entry written .startup live pc sp
  obtain ⟨_, check, checkLength, publicCheck⟩ := checkResult (replies := replies) entry written .startup live sp
  let past := afterResult .startup targets replies s.rip u
  have pastSP : past.regs.rsp = spillAddress s 11 := returnedSP sp s.rip .startup targets replies
  have newWrites : Writes (allowedWrites s) s.mem past.mem := returnedWrites entry written sp .startup replies
  have atContext : past.regs.rbx = (context s).base := rbx
  have bytes : contextEncoded (context s).base past old := callLeavesContext entry sp encoded .startup replies
  have savedPast : SavedSpills s past := by
    have preserved := callLeavesSavedSpills entry sp saved .startup replies
    exact ⟨preserved.words, preserved.ambient⟩
  by_cases ok : replies.cleanup.completion.result = 0
  · have resultPC : past.rip = (wrap 22).pc s.rip := by
      change (if replies.cleanup.completion.result = 0 then wrap 22 else wrap 26).pc s.rip = _
      rw [if_pos ok]
    obtain ⟨_, final, out, returned, outLength, publicOut⟩ := finishMarker (replies := replies) (u := past) entry
      live newWrites pastSP atContext bytes savedPast .released (wrap 22) resultPC (Or.inl ⟨rfl, rfl⟩)
    rw [cleanupOutcome, Discv5.ShellClose.Windows.cleanupOutcome, if_pos ok]
    refine ⟨_, final, call.append (check.append out), returned, by simp [List.length_append, callTrace, checkLength]; omega, ?_⟩
    rw [publicCleanup, if_pos ok, callPublic (s := s) (name := .startup) (replies := replies) pc sp .cleanup rfl, publicCheck, publicOut]
    simp [List.append_assoc, NativeImport.reply]
  · have resultPC : past.rip = (wrap 26).pc s.rip := by
      change (if replies.cleanup.completion.result = 0 then wrap 22 else wrap 26).pc s.rip = _
      rw [if_neg ok]
    obtain ⟨_, final, out, returned, outLength, publicOut⟩ := finishMarker (replies := replies) (u := past) entry
      live newWrites pastSP atContext bytes savedPast .startupUnknown (wrap 26) resultPC (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [cleanupOutcome, Discv5.ShellClose.Windows.cleanupOutcome, if_neg ok]
    refine ⟨_, final, call.append (check.append out), returned, by simp [List.length_append, callTrace, checkLength]; omega, ?_⟩
    rw [publicCleanup, if_neg ok, callPublic (s := s) (name := .startup) (replies := replies) pc sp .cleanup rfl, publicCheck, publicOut]
    simp [List.append_assoc, NativeImport.reply]

private theorem selectStartup {g : Grants} {targets : ImportTargets} {c old : Context}
    {replies : Replies} {s u : Cpu} (entry : Entry g targets c s) (live : u.ms = none)
    (written : Writes (allowedWrites s) s.mem u.mem)
    (rbx : u.regs.rbx = (context s).base) (encoded : contextEncoded (context s).base u old)
    (pc : u.rip = (wrap 17).pc s.rip) :
    ∃ trace, CertifiedReplay s targets replies u trace []
      ((checkedMem u 16 0 ((wrap 18).pc s.rip)).setRip
        ((if old.life.encoding = 0 then wrap 27 else wrap 19).pc s.rip)) ∧ trace.length = 2 ∧ trace = publicStartupCheck s.rip (context s).base := by
  let mid := checkedMem u 16 0 ((wrap 18).pc s.rip)
  have tested := compareMem (replies := replies) entry written (wrap 17) (wrap 18) 16 0 live pc rfl rfl
  have branch := executeBranch (replies := replies) (u := mid) entry written (wrap 18) (wrap 27) (wrap 19)
    .e 37 live rfl rfl rfl rfl
  have equal : mid.flags.zf = (old.life.encoding == 0#64) := by
    change (Flags.sub .q (u.mem.readSize .q (u.regs.rbx + 16)) 0 u.flags).zf = _
    rw [rbx, encoded.2]
    exact cmpZero _ _ _
  have next : branchTo mid .e ((wrap 27).pc s.rip) ((wrap 19).pc s.rip) =
      mid.setRip ((if old.life.encoding = 0 then wrap 27 else wrap 19).pc s.rip) := by
    unfold branchTo
    change mid.setRip (if mid.flags.zf then (wrap 27).pc s.rip else (wrap 19).pc s.rip) = _
    rw [equal]
    cases old.life <;> rfl
  rw [next] at branch
  refine ⟨_, tested.append branch, rfl, ?_⟩
  have loadObs : observe u (wrap 17).instruction = atSite s.rip (wrap 17) (some ((context s).base + 16, 8)) := by
    change (⟨u.rip, 5, some (u.regs.rbx + 16, 8), none, [], none⟩ : Observation) = _
    rw [pc, rbx]
    rfl
  have branchObs : observe mid (wrap 18).instruction = atSite s.rip (wrap 18) := rfl
  rw [loadObs, branchObs]
  rfl

private theorem maybeStartup {g : Grants} {targets : ImportTargets} {c old : Context}
    {replies : Replies} {s u : Cpu} (entry : Entry g targets c s) (live : u.ms = none)
    (written : Writes (allowedWrites s) s.mem u.mem) (sp : u.regs.rsp = spillAddress s 11)
    (rbx : u.regs.rbx = (context s).base) (encoded : contextEncoded (context s).base u old)
    (pc : u.rip = (wrap 17).pc s.rip) (life : old.life = .released ∨ old.life = .started)
    (saved : SavedSpills s u) :
    ∃ trace final,
      CertifiedReplay s targets replies u trace
        (if old.life = .started then [(.cleanup, replies.cleanup.completion)] else []) final ∧
      Returned s final (if old.life = .started then {old with life := cleanupOutcome replies.cleanup.completion} else old) ∧ trace.length ≤ 18 ∧ trace = publicStartup s.rip s.regs.rsp (context s).base targets old.life
        replies.cleanup.completion.result (replies.cleanup.homeWrites.map Prod.fst) := by
  obtain ⟨_, selected, selectedLength, publicSelected⟩ := selectStartup (replies := replies) entry live written rbx encoded pc
  rcases life with released | started
  · have nil : old.life.encoding = 0 := by rw [released]; rfl
    rw [if_pos nil] at selected
    rw [released]
    let v := (checkedMem u 16 0 ((wrap 18).pc s.rip)).setRip ((wrap 27).pc s.rip)
    have finish := tailReturns (replies := replies) (u := v) entry live written rfl sp encoded ⟨saved.words, saved.ambient⟩
    refine ⟨_, _, selected.append finish.1, finish.2,
      by rw [List.length_append, selectedLength]; change 2 + 9 ≤ 18; decide, ?_⟩
    rw [publicStartup, if_neg (by decide), publicSelected, tailPublic (s := s) (u := v) live rfl sp]
  · have yes : old.life.encoding ≠ 0 := by rw [started]; decide
    rw [if_neg yes] at selected
    rw [started]
    let v := (checkedMem u 16 0 ((wrap 18).pc s.rip)).setRip ((wrap 19).pc s.rip)
    obtain ⟨_, final, out, returned, outLength, publicOut⟩ :=
      teardownStartup (replies := replies) (u := v) entry live written sp rbx encoded rfl ⟨saved.words, saved.ambient⟩
    refine ⟨_, final, selected.append out, returned, by rw [List.length_append, selectedLength]; omega, ?_⟩
    rw [publicStartup, if_pos rfl, publicSelected, publicOut]

private theorem teardownSocket {g : Grants} {targets : ImportTargets} {c old : Context}
    {replies : Replies} {s u : Cpu} (entry : Entry g targets c s) (live : u.ms = none)
    (written : Writes (allowedWrites s) s.mem u.mem) (sp : u.regs.rsp = spillAddress s 11)
    (rbx : u.regs.rbx = (context s).base) (handle : u.regs.rcx = old.slot)
    (encoded : contextEncoded (context s).base u old) (life : old.life = .started)
    (pc : u.rip = (wrap 13).pc s.rip) (saved : SavedSpills s u) :
    ∃ trace final, CertifiedReplay s targets replies u trace
      (activeEffects old.slot replies.close.completion replies.cleanup.completion) final ∧
      Returned s final (activeOutcome old replies.close.completion replies.cleanup.completion) ∧ trace.length ≤ 24 ∧ trace = publicSocket s.rip s.regs.rsp (context s).base old.slot targets
        replies.close.completion.result replies.cleanup.completion.result
        (replies.close.homeWrites.map Prod.fst) (replies.cleanup.homeWrites.map Prod.fst) := by
  have native := executeCall (replies := replies) entry written .socket live pc sp
  have call : CertifiedReplay s targets replies u (callTrace .socket targets replies s.rip u)
      [(.closeSocket old.slot, replies.close.completion)] (afterCall .socket targets replies s.rip u) := by
    simpa only [NativeImport.request, NativeImport.reply, handle] using native
  obtain ⟨_, check, checkLength, publicCheck⟩ := checkResult (replies := replies) entry written .socket live sp
  let past := afterResult .socket targets replies s.rip u
  have pastSP : past.regs.rsp = spillAddress s 11 := returnedSP sp s.rip .socket targets replies
  have newWrites : Writes (allowedWrites s) s.mem past.mem := returnedWrites entry written sp .socket replies
  have atContext : past.regs.rbx = (context s).base := rbx
  have bytes : contextEncoded (context s).base past old := callLeavesContext entry sp encoded .socket replies
  have savedPast : SavedSpills s past := by
    have preserved := callLeavesSavedSpills entry sp saved .socket replies
    exact ⟨preserved.words, preserved.ambient⟩
  by_cases ok : replies.close.completion.result = 0
  · have resultPC : past.rip = (wrap 16).pc s.rip := by
      change (if replies.close.completion.result = 0 then wrap 16 else wrap 24).pc s.rip = _
      rw [if_pos ok]
    let clear := stored past (socketField s).base closed ((wrap 17).pc s.rip)
    have addr : past.regs.rbx + 0 = (socketField s).base := by
      change past.regs.rbx + 0#64 = _
      rw [BitVec.add_zero, atContext]
      rfl
    have mark : CertifiedReplay s targets replies past [observe past (wrap 16).instruction] [] clear :=
      executeStore entry newWrites (wrap 16) (wrap 17) 7 0 closed live resultPC rfl rfl addr
    have cleared := storeWrites entry newWrites (Or.inl rfl) closed ((wrap 17).pc s.rip)
    have sentinel := socketEncoding s past old closed ((wrap 17).pc s.rip) bytes
    obtain ⟨_, final, startup, result, startupLength, publicStartupTail⟩ := maybeStartup (replies := replies) (u := clear)
      entry live cleared pastSP atContext sentinel rfl (Or.inr life)
      (storeLeavesSavedSpills entry savedPast (Or.inl rfl) _ _)
    rw [activeEffects, if_pos ok, activeOutcome, if_pos ok]
    dsimp only at startup result
    rw [life] at startup result publicStartupTail
    refine ⟨_, final, call.append (check.append (mark.append startup)), result,
      by simp [List.length_append, callTrace, checkLength]; omega, ?_⟩
    have storeObs : observe past (wrap 16).instruction = atSite s.rip (wrap 16) none (some ((context s).base, 8)) := by
      change (⟨past.rip, 7, none, some (past.regs.rbx + 0#64, 8), [], none⟩ : Observation) = _
      rw [resultPC, BitVec.add_zero, atContext]
      rfl
    rw [publicSocket, if_pos ok, callPublic (s := s) (name := .socket) (replies := replies) pc sp (.closeSocket old.slot)
      (congrArg Request.closeSocket handle), publicCheck, storeObs, publicStartupTail]
    simp [List.append_assoc, NativeImport.reply]
  · have resultPC : past.rip = (wrap 24).pc s.rip := by
      change (if replies.close.completion.result = 0 then wrap 16 else wrap 24).pc s.rip = _
      rw [if_neg ok]
    obtain ⟨_, final, out, returned, outLength, publicOut⟩ := finishMarker (replies := replies) (u := past)
      entry live newWrites pastSP atContext bytes savedPast .socketUnknown (wrap 24) resultPC (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [activeEffects, if_neg ok, activeOutcome, if_neg ok]
    refine ⟨_, final, call.append (check.append out), returned, by simp [List.length_append, callTrace, checkLength]; omega, ?_⟩
    rw [publicSocket, if_neg ok, callPublic (s := s) (name := .socket) (replies := replies) pc sp (.closeSocket old.slot)
      (congrArg Request.closeSocket handle), publicCheck, publicOut]
    simp [List.append_assoc, NativeImport.reply]

theorem execute {g : Grants} {targets : ImportTargets} {c : Context}
    {replies : Replies} {s : Cpu} (entry : Entry g targets c s) :
    ∃ trace final, CertifiedReplay s targets replies s trace
      (expectedEffects c replies.close.completion replies.cleanup.completion) final ∧
      Returned s final (expectedContext c replies.close.completion replies.cleanup.completion) ∧ trace.length ≤ 37 ∧ trace = publicExecution s.rip s.regs.rsp (context s).base c targets
        replies.close.completion.result replies.cleanup.completion.result
        (replies.close.homeWrites.map Prod.fst) (replies.cleanup.homeWrites.map Prod.fst) := by
  by_cases unresolved : c.life = .socketUnknown ∨ c.life = .startupUnknown
  · have inactive : c.life ≠ .started := by
      intro active
      rcases unresolved with h | h <;> rw [active] at h <;> contradiction
    obtain ⟨trace, final, replay, returned, length, publicTrace⟩ := noRetry (replies := replies) entry unresolved
    rw [expectedEffects, expectedContext, if_neg inactive, if_neg inactive]
    exact ⟨trace, final, replay, returned, by omega, by rw [publicExecution, if_pos unresolved]; exact publicTrace⟩
  · have lifecycle : c.life = .released ∨ c.life = .started := by
      cases life : c.life
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (unresolved (Or.inl life))
      · exact False.elim (unresolved (Or.inr life))
    have decoded : lifecycleSite c.life = wrap 10 := by rcases lifecycle with h | h <;> rw [h] <;> rfl
    obtain ⟨_, selectLife, lifeLength, publicLife⟩ := selectLifecycle (replies := replies) entry
    obtain ⟨_, selectSocket, socketLength, publicHandleTrace⟩ := selectHandle (replies := replies) entry decoded
    have front := selectLife.append selectSocket
    let u := handleSelected s c
    have encoded : contextEncoded (context s).base u c := initialEncoding entry
    have written : Writes (allowedWrites s) s.mem u.mem := spillsWrites entry 6 (by decide)
    have rbx : u.regs.rbx = (context s).base := rfl
    have saved : SavedSpills s u := ⟨(fun k fit => savedSpill entry 6 (by decide) fit), rfl, rfl, rfl, rfl⟩
    by_cases absent : c.slot = closed
    · have pc : u.rip = (wrap 17).pc s.rip := congrArg (fun site : Site => site.pc s.rip) (if_pos absent)
      obtain ⟨_, final, out, returned, outLength, publicOut⟩ := maybeStartup (replies := replies) (u := u)
        entry entry.live written rfl rbx encoded pc lifecycle saved
      simp only [expectedEffects, expectedContext, if_pos absent]
      refine ⟨_, final, front.append out, returned, by simp [List.length_append, lifeLength, socketLength]; omega, ?_⟩
      rw [publicExecution, if_neg unresolved, if_pos absent, publicLife, publicHandleTrace, publicOut, List.append_assoc]
    · have life : c.life = .started := by
        rcases lifecycle with h | h
        · exfalso
          apply absent
          have valid := entry.lifecycle
          unfold Context.Valid at valid
          simpa only [h] using valid
        · exact h
      have pc : u.rip = (wrap 13).pc s.rip := congrArg (fun site : Site => site.pc s.rip) (if_neg absent)
      obtain ⟨_, final, out, returned, outLength, publicOut⟩ := teardownSocket (replies := replies) (u := u)
        entry entry.live written rfl rbx rfl encoded life pc saved
      rw [expectedEffects, if_pos life, if_neg absent, expectedContext, if_pos life, if_neg absent]
      refine ⟨_, final, front.append out, returned, by simp [List.length_append, lifeLength, socketLength]; omega, ?_⟩
      rw [publicExecution, if_neg unresolved, if_neg absent, publicLife, publicHandleTrace, publicOut, List.append_assoc]

theorem refine {g : Grants} {targets : ImportTargets} {c : Context}
    {replies : Replies} {s : Cpu} (entry : Entry g targets c s)
    (owner : Nat) (socket : Option Socket) (r : ResourceState) (authority : Authority c owner socket r) :
    ∃ trace effects final result r',
      Replay s targets replies s trace effects final ∧ Run owner socket (reference c) r effects result r' ∧
      Returned s final result.context ∧ result.context.Valid ∧ result.status = 0 ∧ effects.length ≤ 2 := by
  obtain ⟨_, final, replay, returned, _, _⟩ := execute (replies := replies) entry
  obtain ⟨r', step⟩ := referenceExists c replies.close.completion replies.cleanup.completion owner socket r authority
  have valid := Discv5.ShellClose.Windows.reference_returns_valid owner socket entry.lifecycle step
  exact ⟨_, _, final, _, r', replay.erase, step, returned, valid⟩

theorem completed {g : Grants} {targets : ImportTargets} {c : Context}
    {replies : Replies} {s final : Cpu} {trace : List Observation} {effects : List (Request × Completion)}
    (entry : Entry g targets c s) (replay : Replay s targets replies s trace effects final)
    (stop : final.rip = continuation s) :
    effects = expectedEffects c replies.close.completion replies.cleanup.completion ∧
      Returned s final (expectedContext c replies.close.completion replies.cleanup.completion) ∧ trace.length ≤ 37 ∧ trace = publicExecution s.rip s.regs.rsp (context s).base c targets
        replies.close.completion.result replies.cleanup.completion.result
        (replies.close.homeWrites.map Prod.fst) (replies.cleanup.homeWrites.map Prod.fst) := by
  obtain ⟨otherTrace, otherFinal, complete, returned, length, exactObs⟩ := execute (replies := replies) entry
  obtain ⟨rfl, rfl, rfl⟩  := complete.erase.uniqueAtContinuation entry.distinct returned.pc replay stop
  exact ⟨rfl, returned, length, exactObs⟩

theorem boundedReturn {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies}
    {s : Cpu} (entry : Entry g targets c s) :
    ∃ trace effects final, Replay s targets replies s trace effects final ∧
      final.rip = continuation s ∧ trace.length ≤ 37 ∧
      ∀ otherTrace otherEffects otherFinal, Replay s targets replies s otherTrace otherEffects otherFinal →
        otherFinal.rip = continuation s → otherTrace = trace ∧ otherEffects = effects ∧ otherFinal = final := by
  obtain ⟨trace, final, complete, returned, length, _⟩ := execute (replies := replies) entry
  exact ⟨trace, _, final, complete.erase, returned.pc, length, fun _ _ _ replay stop =>
    replay.uniqueAtContinuation entry.distinct stop complete.erase returned.pc⟩

theorem completedRefinement {g : Grants} {targets : ImportTargets} {c : Context}
    {replies : Replies} {s final : Cpu} {trace : List Observation} {effects : List (Request × Completion)}
    (entry : Entry g targets c s) (replay : Replay s targets replies s trace effects final)
    (stop : final.rip = continuation s)
    (owner : Nat) (socket : Option Socket) (initial : ResourceState)
    (authority : Authority c owner socket initial) :
    ∃ result resources, Run owner socket (reference c) initial effects result resources ∧
      Returned s final result.context ∧ result.context.Valid ∧ result.status = 0 ∧ effects.length ≤ 2 := by
  obtain ⟨otherTrace, otherEffects, otherFinal, result, resources, complete, referenceRun, returned, valid⟩ :=
    refine (replies := replies) entry owner socket initial authority
  obtain ⟨_, rfl, rfl⟩ := complete.uniqueAtContinuation entry.distinct returned.pc replay stop
  exact ⟨result, resources, referenceRun, returned, valid⟩

end Discv5.ShellClose.X86_64.Windows
