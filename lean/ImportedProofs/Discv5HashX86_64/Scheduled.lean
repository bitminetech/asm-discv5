import ImportedProofs.Discv5HashX86_64.CallAudit
import ImportedProofs.Discv5HashX86_64.RestoreAudit
import ImportedProofs.Discv5HashX86_64.Effects

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment platformState savedReg byteView)
open Crypto.ARM64.Imported (caller_region_contains_offset memoryBytes32)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState readyReturn returnSlots restoreSlot releaseFrame)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def suffixEvents (base frame callerSP choice : Val) : List Event :=
  (if choice = 0#64 then [(base + 74#64, skipKeccak, [])] else []) ++
    restoreEvents base frame callerSP

def prefixEvents (base sha keccak : Val) (s : Cpu) (n : Nat) : List Event :=
  prepareEvents base (localBase s) (s.regs.get .rdi) n ++
    [digestCallEvent base sha keccak (localBase s) (s.regs.get .rcx)]

private theorem audited_suffix {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s prepared childOut out : Cpu} {n : Nat} {authority : Authority}
    {env : Environment (scope s n base sha keccak)} {tick : Nat} {start : Mem}
    {inst : Instr} {events : List Event}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (ready : Prepared base shaWord keccakWord s prepared n)
    (stage : DigestStage base sha keccak s prepared childOut n env tick start inst events)
    (returned : WrapperReturn base s out n {childOut with rip := base + 81#64})
    (resume : if selector prepared = 0#64 then
        fetch base childOut = some skipKeccak ∧ step skipKeccak childOut = {childOut with rip := base + 81#64}
      else childOut = {childOut with rip := base + 81#64}) :
    let suffix := suffixEvents base (localBase s) (s.regs.get .rsp) (s.regs.get .rcx)
    LocalPath base childOut suffix out ∧
      (∀ event ∈ suffix, AllowedEvent (scope s n base sha keccak) event) ∧
      out.ms = childOut.ms ∧ out.regs.get .rax = childOut.regs.get .rax := by
  let middle := {childOut with rip := base + 81#64}
  have df : childOut.flags.df = false :=
    (congrArg (fun p => p.2.2.2.2.2) stage.platform).trans ready.forward
  have code := code_after_digest entry.regions entry.live entry.countBound entry.wrapper stage
  have letter := link_after_digest entry.regions entry.live entry.countBound stage
  have stackAt : middle.regs.get .rsp + 344#64 + 48#64 = s.regs.get .rsp := by
    change childOut.regs.get .rsp + 344#64 + 48#64 = _
    rw [stage.stack, BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  have canonical : canonical (middle.mem.readSize .q (middle.regs.get .rsp + 344#64 + 48#64)) = true := by
    rw [stackAt]
    exact letter ▸ entry.link
  obtain ⟨restorePath, restoreGrants⟩ :=
    audited_restore entry.regions middle shaWord keccakWord rfl stage.live df stage.stack code canonical
  have outEq := returned.run.run_eq
  rw [Crypto.HMACSHA256.X86_64.return_run middle _ _ stage.live canonical] at outEq
  rw [outEq] at restorePath
  have returnsLiveAndStatus : out.ms = childOut.ms ∧ out.regs.get .rax = childOut.regs.get .rax := by
    rw [← outEq]
    simp only [restoredState, readyReturn, returnSlots, List.foldl_cons, List.foldl_nil,
        restoreSlot, releaseFrame, Regs.get_set_ne _ .rsp .rax _ (by decide),
        Regs.get_set_ne _ .r15 .rax _ (by decide), Regs.get_set_ne _ .r14 .rax _ (by decide),
        Regs.get_set_ne _ .r13 .rax _ (by decide), Regs.get_set_ne _ .r12 .rax _ (by decide),
        Regs.get_set_ne _ .rbp .rax _ (by decide), Regs.get_set_ne _ .rbx .rax _ (by decide)]
    exact ⟨rfl, rfl⟩
  by_cases selected : selector prepared = 0#64
  · rw [if_pos selected] at resume
    have pc : childOut.rip = base + 74#64 :=
      by simpa only [resumeOffset, callOffset, if_pos selected] using stage.resume
    have tail : LocalPath base (step skipKeccak childOut) [] middle := by
      rw [resume.2]
      exact .done _
    have one := LocalPath.step stage.live df (.scalar ⟨.jump 5,rfl⟩) resume.1 rfl tail
    have one' : LocalPath base childOut [(base + 74#64, skipKeccak, [])] middle := by
      rwa [pc] at one
    dsimp only [suffixEvents]
    rw [← ready.choice, if_pos selected]
    refine ⟨one'.append restorePath, append_owned ?_ restoreGrants, returnsLiveAndStatus⟩
    intro event member
    obtain rfl := List.mem_singleton.mp member
    exact quiet_owned (off := 74) (i := skipKeccak) entry.regions (by decide)
  · rw [if_neg selected] at resume
    change childOut = middle at resume
    dsimp only [suffixEvents]
    rw [← ready.choice, if_neg selected, List.nil_append]
    exact ⟨resume.symm ▸ restorePath, restoreGrants, returnsLiveAndStatus⟩

structure ScheduledResult (s out : Cpu) (n : Nat) : Prop where
  running : out.ms = none
  status : out.regs.get .rax = BitVec.ofNat 64 (reference (s.regs.get .rcx) (messageAt s n)).1
  platform : platformState out = platformState s
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  digest : memoryBytes32 (byteView out.mem) (s.regs.get .rdx) =
    (reference (s.regs.get .rcx) (messageAt s n)).2.map UInt8.toBitVec

theorem scheduled_wrapper {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s : Cpu} {n : Nat} {authority : Authority}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (env : Environment (scope s n base sha keccak)) (tick : Nat) :
    let setupTrace := prefixEvents base sha keccak s n
    let suffix := suffixEvents base (localBase s) (s.regs.get .rsp) (s.regs.get .rcx)
    ∃ (prepared entered childOut out : Cpu) (child : List Event),
      Prepared base shaWord keccakWord s prepared n ∧
      PublicDigestTrace base sha keccak prepared (messageAt s n) child ∧
      LocalSchedule base env tick s setupTrace entered ∧
      DigestExecution base sha keccak prepared (messageAt s n) env (tick+setupTrace.length)
        entered.mem childOut child ∧
      LocalSchedule base env (tick+setupTrace.length+child.length) childOut suffix out ∧
      (∀ event ∈ setupTrace ++ child ++ suffix, AllowedEvent (scope s n base sha keccak) event) ∧
      ScheduledResult s out n := by
  obtain ⟨prepared, ready⟩ := checked_preparation entry
  obtain ⟨setup, setupGrant⟩ := audited_prefix entry ready
  obtain ⟨call, callGrant⟩ := audited_call entry ready
  let setupTrace := prefixEvents base sha keccak s n
  have path := setup.append call
  have prefixGrant : ∀ event ∈ setupTrace, AllowedEvent (scope s n base sha keccak) event := by
    apply append_owned setupGrant
    intro event member
    obtain rfl := List.mem_singleton.mp member
    exact callGrant
  have image (j : Nat) (within : j < extent) :
      (scope s n base sha keccak).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inl (caller_region_contains_offset _ entry.regions.codeValid j within))))
  obtain ⟨enteredMem, ranPrefix, callIntact⟩ :=
    path.schedule env image prefixGrant tick s.mem (KeepsBorrowed.refl _ _)
  obtain ⟨inst, childOut, child, stage⟩ :=
    checked_digest_stage entry ready env (tick+setupTrace.length) enteredMem callIntact
  obtain ⟨returnedCpu, returned, resume⟩ := checked_return_stage entry stage
  obtain ⟨restore, suffixGrant, running, status⟩ := audited_suffix entry ready stage returned resume
  obtain ⟨finalMem, ranSuffix, returnedIntact⟩ :=
    restore.schedule env image suffixGrant (tick+setupTrace.length+child.length) childOut.mem
      (KeepsBorrowed.refl _ _)
  refine ⟨prepared, _, childOut, _, child, ready, stage.trace, ranPrefix, stage.execution, ranSuffix,
    append_owned (append_owned prefixGrant stage.access) suffixGrant, ?_⟩
  have childPlatform : platformState (childState base prepared sha keccak) = platformState prepared := rfl
  have prefixPlatform : platformState prepared = platformState s :=
    childPlatform.symm.trans path.platform
  refine ⟨running.trans stage.live, status.trans stage.status,
    restore.platform.trans (stage.platform.trans prefixPlatform),
    returned.link, returned.stack, returned.saved, ?_⟩
  rw [← returned.digest]
  apply Vector.ext
  intro i hi
  simp only [memoryBytes32, Vector.getElem_ofFn]
  exact (returnedIntact _ (.inr (.inr
    (caller_region_contains_offset _ entry.regions.digestValid i hi))))

end Discv5.Hash.X86_64
