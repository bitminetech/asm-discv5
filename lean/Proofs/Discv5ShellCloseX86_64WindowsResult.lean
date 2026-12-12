import Proofs.Discv5ShellCloseX86_64WindowsCall
import Proofs.Discv5ShellCloseX86_64WindowsStore
import Proofs.Discv5ShellCloseX86_64WindowsNoRetry

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Completion Request Lifecycle)
open Discv5.ShellClose.X86_64.MacOS (Writes)
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 5500
set_option maxHeartbeats 900000

def resultSite (name : NativeImport) : Site :=
  match name with
  | .socket => wrap 15
  | .startup => wrap 21

def successSite (name : NativeImport) : Site :=
  match name with
  | .socket => wrap 16
  | .startup => wrap 22

def errorSite (name : NativeImport) : Site :=
  match name with
  | .socket => wrap 24
  | .startup => wrap 26

def testedDestination (base : Val) (name : NativeImport) (completion : Completion) : Val :=
  (if completion.result = 0 then successSite name else errorSite name).pc base

def afterResult (name : NativeImport) (targets : ImportTargets) (replies : Replies) (base : Val) (u : Cpu) : Cpu :=
  (tested (afterCall name targets replies base u)).setRip (testedDestination base name (name.reply replies).completion)

def publicResult (base : Val) (name : NativeImport) : List Observation :=
  [atSite base name.resume, atSite base (resultSite name)]

theorem checkResult {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies} {s u : Cpu}
    (entry : Entry g targets c s) (written : Writes (allowedWrites s) s.mem u.mem)
    (name : NativeImport) (live : u.ms = none) (sp : u.regs.rsp = spillAddress s 11) :
    ∃ trace, CertifiedReplay s targets replies (afterCall name targets replies s.rip u) trace []
      (afterResult name targets replies s.rip u) ∧ trace.length = 2 ∧ trace = publicResult s.rip name := by
  let v := afterCall name targets replies s.rip u
  have liveV : v.ms = none := live
  have vmem := returnedWrites entry written sp name replies
  have pc := returnedPC s.rip name targets replies u
  have decodeTest : name.resume.instruction = testResult := by cases name <;> rfl
  have test : step name.resume.instruction v = tested v := by
    rw [decodeTest, test_retirement v liveV]
  have first := executeSite (replies := replies) (u := v) entry vmem name.resume pc liveV test
  have testedPC : (tested v).rip = (resultSite name).pc s.rip := by
    change v.rip + 2#64 = _
    rw [pc]
    exact advanceSite s.rip name.resume _ 2 (by cases name <;> rfl)
  have status : (tested v).flags.zf = ((name.reply replies).completion.result == 0#32) :=
    (tested_zf v).trans (congrArg (· == 0#32) (native_result (name.reply replies) (atAPI name targets s.rip u)))
  have second : ∃ trace, CertifiedReplay s targets replies (tested v) trace [] (afterResult name targets replies s.rip u) ∧ trace.length = 1 ∧
      trace = [atSite s.rip (resultSite name)] := by
    have finish (dest next : Site) (named : dest = errorSite name) (normal : next = successSite name) :
        branchTo (tested v) .ne (dest.pc s.rip) (next.pc s.rip) = afterResult name targets replies s.rip u := by
      unfold branchTo
      change (tested v).setRip (if !(tested v).flags.zf then dest.pc s.rip else next.pc s.rip) = _
      rw [status, named, normal]
      unfold afterResult testedDestination
      by_cases ok : (name.reply replies).completion.result = 0#32
      · simp only [ok, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false]
        rfl
      · have notZero := beq_eq_false_iff_ne.mpr ok
        rw [notZero]
        simp only [Bool.not_false, if_true]
        have branch : ¬ (name.reply replies).completion.result = (0 : BitVec 32) := ok
        rw [if_neg branch]
    cases name
    · have jump := executeBranch (replies := replies) (u := tested v) entry vmem (wrap 15)
        (wrap 24) (wrap 16) .ne 33 liveV testedPC rfl rfl rfl
      refine ⟨_, (finish (wrap 24) (wrap 16) rfl rfl) ▸ jump, rfl, ?_⟩
      change ([⟨(tested v).rip, 2, none, none, [], none⟩] : List Observation) = _
      rw [testedPC]
      rfl
    · have jump := executeBranch (replies := replies) (u := tested v) entry vmem (wrap 21)
        (wrap 26) (wrap 22) .ne 20 liveV testedPC rfl rfl rfl
      refine ⟨_, (finish (wrap 26) (wrap 22) rfl rfl) ▸ jump, rfl, ?_⟩
      change ([⟨(tested v).rip, 2, none, none, [], none⟩] : List Observation) = _
      rw [testedPC]
      rfl
  obtain ⟨_, tail, length, publicTail⟩ := second
  refine ⟨_, first.append tail, by simp [length], ?_⟩
  have front : observe v name.resume.instruction = atSite s.rip name.resume := by
    cases name <;> change (⟨v.rip, 2, none, none, [], none⟩ : Observation) = _ <;> rw [pc] <;> rfl
  rw [front, publicTail]
  rfl

abbrev cleanupOutcome := Discv5.ShellClose.Windows.cleanupOutcome

def publicMarker (base ptr : Val) (tag : Lifecycle) : List Observation :=
  match tag with
  | .released => [atSite base (wrap 22) none (some (ptr + 16, 8)), atSite base (wrap 23)]
  | .socketUnknown => [atSite base (wrap 24) none (some (ptr + 16, 8)), atSite base (wrap 25)]
  | .startupUnknown => [atSite base (wrap 26) none (some (ptr + 16, 8))]
  | .started => []

theorem finishMarker {g : Grants} {targets : ImportTargets} {c old : Context}
    {replies : Replies} {s u : Cpu} (entry : Entry g targets c s) (live : u.ms = none)
    (written : Writes (allowedWrites s) s.mem u.mem) (sp : u.regs.rsp = spillAddress s 11)
    (rbx : u.regs.rbx = (context s).base)
    (encoded : contextEncoded (context s).base u old) (saved : SavedSpills s u)
    (tag : Lifecycle)
    (site : Site)
    (whereAt : u.rip = site.pc s.rip)
    (tagSite : (tag = .released ∧ site = wrap 22) ∨
      (tag = .socketUnknown ∧ site = wrap 24) ∨ (tag = .startupUnknown ∧ site = wrap 26)) :
    ∃ trace final, CertifiedReplay s targets replies u trace [] final ∧ Returned s final {old with life := tag} ∧ trace.length ≤ 11 ∧
      trace = publicMarker s.rip (context s).base tag ++ publicExit s.rip s.regs.rsp := by
  have field : u.regs.rbx + 16 = (lifecycleField s).base := congrArg (· + 16) rbx
  rcases tagSite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let mid := stored u (lifecycleField s).base Lifecycle.released.encoding ((wrap 23).pc s.rip)
    have mark : CertifiedReplay s targets replies u [observe u (wrap 22).instruction] [] mid :=
      executeStore entry written (wrap 22) (wrap 23) 8 16 Lifecycle.released.encoding live whereAt rfl rfl field
    have storedWrites := storeWrites entry written (Or.inr rfl) Lifecycle.released.encoding ((wrap 23).pc s.rip)
    have mutated := lifecycleEncoding s u old Lifecycle.released ((wrap 23).pc s.rip) encoded
    have jump := executeJump (replies := replies) (u := mid) entry storedWrites (wrap 23) (wrap 27) 18 live rfl rfl rfl
    have tail := tailReturns (replies := replies) (u := mid.setRip ((wrap 27).pc s.rip))
      entry live storedWrites rfl sp mutated (storeLeavesSavedSpills entry saved (Or.inr rfl) _ _)
    refine ⟨_, _, mark.append (jump.append tail.1), tail.2, by change 11 ≤ 11; decide, ?_⟩
    have published : observe u (wrap 22).instruction =
        atSite s.rip (wrap 22) none (some ((context s).base + 16, 8)) := by
      change (⟨u.rip, 8, none, some (u.regs.rbx + 16, 8), [], none⟩ : Observation) = _
      rw [whereAt, rbx]
      rfl
    change [observe u (wrap 22).instruction] ++ ([observe mid (wrap 23).instruction] ++
      tailTrace (mid.setRip ((wrap 27).pc s.rip))) = _
    rw [published, tailPublic (s := s) (u := mid.setRip ((wrap 27).pc s.rip)) live rfl sp]
    rfl
  · let mid := stored u (lifecycleField s).base Lifecycle.socketUnknown.encoding ((wrap 25).pc s.rip)
    have mark : CertifiedReplay s targets replies u [observe u (wrap 24).instruction] [] mid :=
      executeStore entry written (wrap 24) (wrap 25) 8 16 Lifecycle.socketUnknown.encoding live whereAt rfl rfl field
    have storedWrites := storeWrites entry written (Or.inr rfl) Lifecycle.socketUnknown.encoding ((wrap 25).pc s.rip)
    have mutated := lifecycleEncoding s u old Lifecycle.socketUnknown ((wrap 25).pc s.rip) encoded
    have jump := executeJump (replies := replies) (u := mid) entry storedWrites (wrap 25) (wrap 27) 8 live rfl rfl rfl
    have tail := tailReturns (replies := replies) (u := mid.setRip ((wrap 27).pc s.rip))
      entry live storedWrites rfl sp mutated (storeLeavesSavedSpills entry saved (Or.inr rfl) _ _)
    refine ⟨_, _, mark.append (jump.append tail.1), tail.2, by change 11 ≤ 11; decide, ?_⟩
    have published : observe u (wrap 24).instruction =
        atSite s.rip (wrap 24) none (some ((context s).base + 16, 8)) := by
      change (⟨u.rip, 8, none, some (u.regs.rbx + 16, 8), [], none⟩ : Observation) = _
      rw [whereAt, rbx]
      rfl
    change [observe u (wrap 24).instruction] ++ ([observe mid (wrap 25).instruction] ++
      tailTrace (mid.setRip ((wrap 27).pc s.rip))) = _
    rw [published, tailPublic (s := s) (u := mid.setRip ((wrap 27).pc s.rip)) live rfl sp]
    rfl
  · let mid := stored u (lifecycleField s).base Lifecycle.startupUnknown.encoding ((wrap 27).pc s.rip)
    have mark : CertifiedReplay s targets replies u [observe u (wrap 26).instruction] [] mid :=
      executeStore entry written (wrap 26) (wrap 27) 8 16 Lifecycle.startupUnknown.encoding live whereAt rfl rfl field
    have storedWrites := storeWrites entry written (Or.inr rfl) Lifecycle.startupUnknown.encoding ((wrap 27).pc s.rip)
    have mutated := lifecycleEncoding s u old Lifecycle.startupUnknown ((wrap 27).pc s.rip) encoded
    have tail := tailReturns (replies := replies) (u := mid) entry live storedWrites rfl sp mutated (storeLeavesSavedSpills entry saved (Or.inr rfl) _ _)
    refine ⟨_, _, mark.append tail.1, tail.2, by change 10 ≤ 11; decide, ?_⟩
    have published : observe u (wrap 26).instruction =
        atSite s.rip (wrap 26) none (some ((context s).base + 16, 8)) := by
      change (⟨u.rip, 8, none, some (u.regs.rbx + 16, 8), [], none⟩ : Observation) = _
      rw [whereAt, rbx]
      rfl
    rw [published, tailPublic (s := s) (u := mid) live rfl sp]
    rfl

end Discv5.ShellClose.X86_64.Windows
