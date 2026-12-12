import Proofs.Discv5ShellCloseARM64WindowsRefine

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Completion Request)
open Discv5.ShellClose.ARM64.MacOS (permitted_slice)
open Discv5.Copy.ARM64 (canRead_split)
open Discv5.ShellSockaddr.ARM64 (Span)
open Discv5.ShellNow.ARM64.System (sitePC)

private theorem noAccess {regions : List Region} {permission : Address → Nat → Bool} :
    Access regions permission none := by simp [Access]

private theorem grantedSpan {regions : List Region} {permission : Address → Nat → Bool}
    {r : Region} (member : r ∈ regions) {ptr : Address} {width : Nat}
    (inside : Span r.base r.size ptr width) (grant : permission ptr width = true) :
    Access regions permission (some (ptr, width)) := by
  intro a n same
  cases same
  exact ⟨⟨r, member, inside⟩, grant⟩

private theorem slice (r : Region) {off width : Nat} (fit : off + width ≤ r.size) :
    Span r.base r.size (r.base + BitVec.ofNat 64 off) width := by
  intro j used
  exact ⟨off + j, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem selfSpan (a : Address) (n : Nat) : Span a n a n :=
  fun i bound => ⟨i, bound, rfl⟩

private theorem siteSpan (a : Address) {i width : Nat} (fits : 4*i+4 ≤ width) :
    Span a width (sitePC a i) 4 := slice ⟨a, width⟩ fits

private theorem readableSlice (m : Memory) (p : Address) {whole off width : Nat}
    (fit : off + width ≤ whole) (grant : m.canRead p whole = true) :
    m.canRead (p + BitVec.ofNat 64 off) width = true := by
  rw [show whole = off + (width + (whole - (off + width))) by omega,
    canRead_split, canRead_split] at grant
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grant).2).1

private theorem frameGrant {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) (off : Nat) (fit : off + 16 ≤ 64) :
    Access (readRegions s) s.mem.canRead (some ((frame s).base + BitVec.ofNat 64 off, 16)) ∧
    Access (allowedWrites s) s.mem.canWrite (some ((frame s).base + BitVec.ofNat 64 off, 16)) :=
  ⟨grantedSpan (r := frame s) (by simp [readRegions]) (slice _ fit)
      (readableSlice _ _ fit entry.frameReadable),
    grantedSpan (r := frame s) (by simp [allowedWrites]) (slice _ fit)
      (permitted_slice (fun _ => rfl) _ _ fit entry.frameWritable)⟩

private theorem contextRead {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) (off : Nat) (fit : off + 8 ≤ 64) :
    Access (readRegions s) s.mem.canRead (some ((context s).base + BitVec.ofNat 64 off, 8)) :=
  grantedSpan (r := context s) (by simp [readRegions]) (slice _ fit)
    (readableSlice _ _ fit entry.contextReadable)

private theorem socketWrite {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) : Access (allowedWrites s) s.mem.canWrite (some ((context s).base, 8)) := by
  apply grantedSpan (r := socketField s) (by simp [allowedWrites]) (selfSpan _ _)
  simpa only [BitVec.add_zero] using
    (permitted_slice (off := 0) (width := 8) (fun _ => rfl) _ _ (by change _ ≤ 64; decide) entry.contextWritable)

private theorem lifeWrite {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) : Access (allowedWrites s) s.mem.canWrite (some ((context s).base + 16, 8)) :=
  grantedSpan (r := lifecycleField s) (by simp [allowedWrites]) (selfSpan _ _)
    (permitted_slice (off := 16) (width := 8) (fun _ => rfl) _ _ (by change _ ≤ 64; decide) entry.contextWritable)

private theorem mainGrant {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) (index : Nat) (bound : index < words.length)
    {reads writes : Option (Address × Nat)}
    (read : Access (readRegions s) s.mem.canRead reads)
    (write : Access (allowedWrites s) s.mem.canWrite writes) :
    Granted s targets (atSite s.pc index reads writes) := by
  have code : Region.mk s.pc (4 * words.length) ∈ codeRegions s := by
    simp [codeRegions, Nat.mul_comm]
  exact ⟨⟨⟨_, code, siteSpan (width := 4 * words.length) _ (by omega)⟩, (entry.bodyLoaded ⟨index, bound⟩).2.1⟩, read, write⟩

private theorem thunkGrant {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) (name : NativeImport) (request : Request)
    (issued : request = match name with | .socket => .closeSocket (c.slot) | .startup => .cleanup) :
    ∀ event ∈ publicCall s.pc targets name request, Granted s targets event := by
  subst request
  cases name <;>
    intro event member <;>
    simp only [publicCall, thunkTrace, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member <;>
    rcases member with eq | eq | eq | eq | eq <;> subst event
  · exact mainGrant entry _ (by decide) noAccess noAccess
  · exact ⟨⟨⟨⟨closePC s.pc, 12⟩, by simp [codeRegions], siteSpan (width := 12) (i := 0) _ (by decide)⟩,
      (entry.closeLoaded ⟨0, by decide⟩).2.1⟩, noAccess, noAccess⟩
  · exact ⟨⟨⟨⟨closePC s.pc, 12⟩, by simp [codeRegions], siteSpan (width := 12) (i := 1) _ (by decide)⟩,
      (entry.closeLoaded ⟨1, by decide⟩).2.1⟩,
      grantedSpan (r := ⟨closeSlot s.pc, 8⟩) (by simp [readRegions, importRegions]) (selfSpan _ _) entry.closeReadable, noAccess⟩
  · exact ⟨⟨⟨⟨closePC s.pc, 12⟩, by simp [codeRegions], siteSpan (width := 12) (i := 2) _ (by decide)⟩,
      (entry.closeLoaded ⟨2, by decide⟩).2.1⟩, noAccess, noAccess⟩
  · exact ⟨⟨rfl, entry.targetsExecutable.1⟩, noAccess, noAccess⟩
  · exact mainGrant entry _ (by decide) noAccess noAccess
  · exact ⟨⟨⟨⟨cleanupPC s.pc, 12⟩, by simp [codeRegions], siteSpan (width := 12) (i := 0) _ (by decide)⟩,
      (entry.cleanupLoaded ⟨0, by decide⟩).2.1⟩, noAccess, noAccess⟩
  · exact ⟨⟨⟨⟨cleanupPC s.pc, 12⟩, by simp [codeRegions], siteSpan (width := 12) (i := 1) _ (by decide)⟩,
      (entry.cleanupLoaded ⟨1, by decide⟩).2.1⟩,
      grantedSpan (r := ⟨cleanupSlot s.pc, 8⟩) (by simp [readRegions, importRegions]) (selfSpan _ _) entry.cleanupReadable, noAccess⟩
  · exact ⟨⟨⟨⟨cleanupPC s.pc, 12⟩, by simp [codeRegions], siteSpan (width := 12) (i := 2) _ (by decide)⟩,
      (entry.cleanupLoaded ⟨2, by decide⟩).2.1⟩, noAccess, noAccess⟩
  · exact ⟨⟨rfl, entry.targetsExecutable.2.1⟩, noAccess, noAccess⟩

private theorem publicEntryGrants {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) :
    ∀ event ∈ entryTrace s.pc s.sp (context s).base, Granted s targets event := by
  intro event mem
  simp only [entryTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h <;> subst event
  · exact mainGrant entry 0 (by decide) noAccess (by simpa only [BitVec.add_zero] using (frameGrant entry 0 (by decide)).2)
  · exact mainGrant entry 1 (by decide) noAccess noAccess
  · exact mainGrant entry 2 (by decide) noAccess (frameGrant entry 16 (by decide)).2
  · exact mainGrant entry 3 (by decide) noAccess (frameGrant entry 32 (by decide)).2
  · exact mainGrant entry 4 (by decide) noAccess (frameGrant entry 48 (by decide)).2
  · exact mainGrant entry 5 (by decide) noAccess noAccess
  · exact mainGrant entry 6 (by decide) (contextRead entry 16 (by decide)) noAccess
  · exact mainGrant entry 7 (by decide) noAccess noAccess
  · exact mainGrant entry 8 (by decide) noAccess noAccess

private theorem publicExitGrants {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) :
    ∀ event ∈ publicExit s.pc s.sp, Granted s targets event := by
  intro event mem
  simp only [publicExit, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h <;> subst event
  · exact mainGrant entry 27 (by decide) noAccess noAccess
  · exact mainGrant entry 28 (by decide) (frameGrant entry 48 (by decide)).1 noAccess
  · exact mainGrant entry 29 (by decide) (frameGrant entry 32 (by decide)).1 noAccess
  · exact mainGrant entry 30 (by decide) (frameGrant entry 16 (by decide)).1 noAccess
  · exact mainGrant entry 31 (by decide) (by simpa only [BitVec.add_zero] using (frameGrant entry 0 (by decide)).1) noAccess
  · exact mainGrant entry 32 (by decide) noAccess noAccess

private theorem publicHandleGrants {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) :
    ∀ event ∈ publicHandle s.pc (context s).base, Granted s targets event := by
  intro event mem
  simp only [publicHandle, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h <;> subst event
  · exact mainGrant entry 9 (by decide) (by simpa only [BitVec.add_zero] using contextRead entry 0 (by decide)) noAccess
  · exact mainGrant entry 10 (by decide) noAccess noAccess
  · exact mainGrant entry 11 (by decide) noAccess noAccess

private theorem publicStartupCheckGrants {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) :
    ∀ event ∈ publicStartupCheck s.pc (context s).base, Granted s targets event := by
  intro event mem
  simp only [publicStartupCheck, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h <;> subst event
  · exact mainGrant entry 16 (by decide) (contextRead entry 16 (by decide)) noAccess
  · exact mainGrant entry 17 (by decide) noAccess noAccess

private theorem publicCleanupGrants {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) (status : BitVec 32) :
    ∀ event ∈ publicCleanup s.pc s.sp (context s).base targets status, Granted s targets event := by
  intro event mem
  unfold publicCleanup at mem
  simp only [List.mem_append, List.mem_singleton] at mem
  rcases mem with ((call | h) | marker) | tail
  · exact thunkGrant entry .startup .cleanup rfl event call
  · subst event
    exact mainGrant entry 19 (by decide) noAccess noAccess
  · split at marker
    · simp only [publicRelease, List.mem_cons, List.not_mem_nil, or_false] at marker
      rcases marker with h | h <;> subst event
      · exact mainGrant entry 20 (by decide) noAccess (lifeWrite entry)
      · exact mainGrant entry 21 (by decide) noAccess noAccess
    · simp only [publicStartupUnknown, List.mem_cons, List.not_mem_nil, or_false] at marker
      rcases marker with h | h <;> subst event
      · exact mainGrant entry 25 (by decide) noAccess noAccess
      · exact mainGrant entry 26 (by decide) noAccess (lifeWrite entry)
  · exact publicExitGrants entry event tail

private theorem publicSocketGrants {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) (closeStatus cleanupStatus : BitVec 32) :
    ∀ event ∈ publicSocket s.pc s.sp (context s).base c.slot targets closeStatus cleanupStatus,
      Granted s targets event := by
  intro event mem
  unfold publicSocket at mem
  simp only [List.mem_append, List.mem_singleton] at mem
  rcases mem with (call | h) | branch
  · exact thunkGrant entry .socket (.closeSocket c.slot) rfl event call
  · subst event
    exact mainGrant entry 13 (by decide) noAccess noAccess
  · split at branch
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at branch
      rcases branch with ((h | h) | test) | cleanup
      · subst event
        exact mainGrant entry 14 (by decide) noAccess noAccess
      · subst event
        exact mainGrant entry 15 (by decide) noAccess (socketWrite entry)
      · exact publicStartupCheckGrants entry event test
      · exact publicCleanupGrants entry cleanupStatus event cleanup
    · simp only [List.mem_append, publicSocketUnknown, List.mem_cons, List.not_mem_nil, or_false] at branch
      rcases branch with (h | h | h) | tail
      · subst event
        exact mainGrant entry 22 (by decide) noAccess noAccess
      · subst event
        exact mainGrant entry 23 (by decide) noAccess (lifeWrite entry)
      · subst event
        exact mainGrant entry 24 (by decide) noAccess noAccess
      · exact publicExitGrants entry event tail

theorem grants {targets : ImportTargets} {c : Context} {replies : Replies} {s final : State}
    {trace : List Observation} {effects : List (Request × Completion)}
    (entry : Entry targets c s) (replay : Replay s targets replies s trace effects final)
    (stop : final.pc = continuation s) :
    ∀ event ∈ trace, Granted s targets event := by
  rw [exactTrace entry replay stop, publicExecution]
  intro event mem
  rcases List.mem_append.mp mem with entryPath | rest
  · exact publicEntryGrants entry event entryPath
  · split at rest
    · exact publicExitGrants entry event rest
    · rcases List.mem_append.mp rest with handle | next
      · exact publicHandleGrants entry event handle
      · split at next
        · rcases List.mem_append.mp next with test | suffix
          · exact publicStartupCheckGrants entry event test
          · split at suffix
            · exact publicCleanupGrants entry _ event suffix
            · exact publicExitGrants entry event suffix
        · exact publicSocketGrants entry _ _ event next

end Discv5.ShellClose.ARM64.Windows
