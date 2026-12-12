import Proofs.Discv5ShellCloseARM64WindowsTrace

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Lifecycle)
open Discv5.ShellClose.ARM64.MacOS (Writes)
open Discv5.ShellNow.ARM64.System (saveMem saved sitePC site_succ popPair popFinal)

private abbrev CloseContext := Discv5.ShellClose.Windows.Context

def clearStatus (s u : State) : State :=
  (u.writeReg64 .x0 0).setPC (sitePC s.pc 28)

structure Returned (s v : State) (c : CloseContext) : Prop where
  pc : v.pc = continuation s
  stack : v.sp = s.sp
  live : v.status = .Running
  status : v.readReg64 .x0 = 0
  contextValue : contextEncoded (context s).base v c
  abi : ABI s v
  writes : Writes (allowedWrites s) s.mem v.mem

theorem zeroStatus {targets : ImportTargets} {c : CloseContext} {replies : Replies} {s u : State}
    (entry : Entry targets c s) (rest : Restoring s u) (pc : u.pc = sitePC s.pc 27) :
    CertifiedReplay s targets replies u [observe u instructions[27]!] [] (clearStatus s u) := by
  apply executeMain entry rest.writes ⟨27, by decide⟩ pc rest.running
  change (u.writeReg64 .x0 0).setPC (u.pc + 4#64) = _
  rw [pc, site_succ]
  rfl

theorem zeroRestorePublic {s u : State} (rest : Restoring s u) (pc : u.pc = sitePC s.pc 27) :
    [observe u instructions[27]!] ++ restoreTrace s (clearStatus s u) = publicExit s.pc s.sp := by
  rw [restorePublic (u := clearStatus s u) rest.sp rfl]
  change ([⟨u.pc, none, none, none⟩] : List Observation) ++ _ = _
  rw [pc]
  rfl

theorem noRetry {targets : ImportTargets} {c : CloseContext} {replies : Replies} {s : State}
    (entry : Entry targets c s) (unresolved : c.life = .socketUnknown ∨ c.life = .startupUnknown) :
    ∃ trace final, CertifiedReplay s targets replies s trace [] final ∧ Returned s final c ∧ trace.length ≤ 15 ∧
      trace = entryTrace s.pc s.sp (context s).base ++ publicExit s.pc s.sp := by
  let selected := lifeSelected s c.life
  have selectedPC : selected.pc = sitePC s.pc 27 := congrArg (sitePC s.pc) (by
    rcases unresolved with h | h <;> rw [h] <;> decide : lifeSite c.life = 27)
  have setup : Restoring s selected :=
    ⟨savedWrites s 4 (by decide), fun _ _ => rfl, rfl, entry.live, Preserved.lifeSelection s c.life⟩
  let u := clearStatus s selected
  have rest : Restoring s u := ⟨setup.writes, setup.saved, setup.sp, setup.running, (setup.preserved.write (r := 0) (by decide) _).setPC _⟩
  have steps := (prologue (replies := replies) entry).append
    ((selectLifecycle (replies := replies) entry).append
      ((zeroStatus (replies := replies) entry setup selectedPC).append
        (restore (replies := replies) entry rest rfl)))
  refine ⟨_, exit s u, steps, ⟨rfl, rfl, entry.live, rfl, ?_, restoreABI rest, rest.writes⟩, by change 15 ≤ 15; decide, ?_⟩
  · change (saved s 4).mem.read64 (context s).base = c.slot ∧
      (saved s 4).mem.read64 ((context s).base + 16) = c.life.encoding
    constructor
    · exact (by simpa only [BitVec.add_zero] using originalContextWord entry 0 (by decide) :
        (saved s 4).mem.read64 (context s).base = s.mem.read64 (context s).base).trans entry.contextValue.1
    · exact (originalContextWord entry 16 (by decide)).trans entry.contextValue.2

  · change prologueTrace s ++ (lifecycleTrace s c.life ++
      ([observe selected instructions[27]!] ++ restoreTrace s (clearStatus s selected))) = _
    rw [← List.append_assoc, entryPublic, zeroRestorePublic setup selectedPC]

end Discv5.ShellClose.ARM64.Windows
