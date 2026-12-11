import Proofs.Discv5ShellSendARM64MacOSPublic
import Proofs.Discv5ShellSockaddrARM64MacOSAuthority

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)
def Span (allowed : Address → Prop) (first : Address) (count : Nat) : Prop :=
  ∀ i < count, allowed (first + BitVec.ofNat 64 i)

set_option maxRecDepth 5000

def readRegions (loader : Loader) (s : State) (act : Action) : List Region :=
  [frame s, helperStack s, context s, actionStorage s act, errnoStorage loader] ++ loaderData s.pc

def writeRegions (s : State) : List Region :=
  [frame s, helperStack s, eventStorage s]

def AccessGranted (regions : List Region) (permit : Address → Nat → Bool)
    (access : Option (Address × Nat)) : Prop :=
  ∀ a n, access = some (a, n) → (∃ r ∈ regions, Span r.Contains a n) ∧ permit a n = true

def Grant (loader : Loader) (s : State) (act : Action) : Observation → Prop
  | .ordinary a =>
    (∃ r ∈ executableRegions s, Span r.Contains a.pc 4) ∧ s.mem.canExec a.pc 4 = true ∧
      AccessGranted (readRegions loader s act) s.mem.canRead a.read ∧
      AccessGranted (writeRegions s) s.mem.canWrite a.write
  | .child a =>
    Span (childCode s).Contains a.pc 4 ∧ s.mem.canExec a.pc 4 = true ∧
      AccessGranted [actionStorage s act] s.mem.canRead a.read ∧
      AccessGranted [frame s] s.mem.canWrite a.write
  | .send target call =>
    target = loader.api .sendto ∧ s.mem.canExec target 4 = true ∧
      Span (actionStorage s act).Contains call.payloadAddress call.payloadLength.toNat ∧
      Span (frame s).Contains call.destinationAddress call.destinationLength.toNat ∧ call.Permitted s.mem ∧
      s.mem.canWrite loader.threadErrno 4 = true
  | .errno target slot =>
    target = loader.api .errno ∧ slot = loader.threadErrno ∧ s.mem.canExec target 4 = true ∧
      s.mem.canRead slot 4 = true
  | .bind target name index stack slot =>
    target = loader.binder ∧ index = bindIndex name ∧ s.mem.canExec target 4 = true ∧
      stack = (helperStack s).base ∧ s.mem.canRead stack 16 = true ∧
      slot = lazySlot s.pc name ∧ loader.binding name = .unresolved ∧ s.mem.canWrite slot 8 = true

private theorem noAccess {regions permit} : AccessGranted regions permit none := by
  intro _ _ h
  contradiction

private theorem grantedAt {r : Region} {regions : List Region} {permit : Address → Nat → Bool}
    (inRegions : r ∈ regions) (valid : r.Valid) (off width : Nat) (fit : off + width ≤ r.size)
    (permission : permit (r.base + BitVec.ofNat 64 off) width = true) :
    AccessGranted regions permit (some (r.base + BitVec.ofNat 64 off, width)) := by
  intro a n eq
  have same := Prod.mk.inj (Option.some.inj eq)
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨⟨r, inRegions, offset_span valid fit⟩, permission⟩

private theorem callerGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (site : Nat) (bound : site < 41)
    {read write : Option (Address × Nat)}
    (reading : AccessGranted (readRegions loader s act) s.mem.canRead read)
    (writing : AccessGranted (writeRegions s) s.mem.canWrite write) :
    Grant loader s act (.ordinary ⟨sitePC s.pc site, read, write⟩) :=
  ⟨⟨code s, by simp [executableRegions], offset_span entry.codeValid (by
      change 4 * site + 4 ≤ 164
      omega)⟩, (entry.image ⟨site, bound⟩).2.1, reading, writing⟩

private theorem callerPlain {loader table socket act s}
    (entry : Entry loader table socket act s) (site : Nat) (bound : site < 41) :
    Grant loader s act (.ordinary ⟨sitePC s.pc site, none, none⟩) :=
  callerGrant entry site bound noAccess noAccess

private theorem callerRead {loader table socket act s}
    (entry : Entry loader table socket act s) (site : Nat) (bound : site < 41)
    (r : Region) (member : r ∈ [frame s, context s, actionStorage s act])
    (off width : Nat) (fit : off + width ≤ r.size) :
    Grant loader s act (.ordinary ⟨sitePC s.pc site, some (r.base + BitVec.ofNat 64 off, width), none⟩) := by
  have valid : r ∈ [frame s, context s, actionStorage s act, eventStorage s] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp
  have permitted : r ∈ [frame s, context s, actionStorage s act, errnoStorage loader] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp
  exact callerGrant entry site bound (grantedAt (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp [readRegions]) (entry.validData r valid)
    off width fit (read_permission (MemoryFrame.same (loader := loader) rfl) (entry.read r permitted) fit)) noAccess

private theorem callerWrite {loader table socket act s}
    (entry : Entry loader table socket act s) (site : Nat) (bound : site < 41)
    (r : Region) (member : r ∈ [frame s, eventStorage s])
    (off width : Nat) (fit : off + width ≤ r.size) :
    Grant loader s act (.ordinary ⟨sitePC s.pc site, none, some (r.base + BitVec.ofNat 64 off, width)⟩) := by
  have valid : r ∈ [frame s, context s, actionStorage s act, eventStorage s] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl <;> simp
  have permitted : r ∈ [frame s, eventStorage s, errnoStorage loader] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl <;> simp
  have writing : r ∈ writeRegions s := by
    simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl <;> simp
  exact callerGrant entry site bound noAccess (grantedAt writing (entry.validData r valid)
    off width fit (write_permission (MemoryFrame.same (loader := loader) rfl) (entry.write r permitted) fit))

private theorem setupGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (a : Observation)
    (member : a ∈ setupTrace s) : Grant loader s act a := by
  simp only [setupTrace, saveTrace, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · simpa [sitePC] using callerWrite entry 0 (by decide) (frame s) (by simp) 0 16 (by simp [frame])
  · exact callerPlain entry 1 (by decide)
  · exact callerWrite entry 2 (by decide) (frame s) (by simp) 16 16 (by simp [frame])
  · exact callerWrite entry 3 (by decide) (frame s) (by simp) 32 16 (by simp [frame])
  · exact callerWrite entry 4 (by decide) (frame s) (by simp) 48 16 (by simp [frame])

private theorem preambleGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (a : Observation)
    (member : a ∈ preambleTrace s) : Grant loader s act a := by
  simp only [preambleTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact callerPlain entry 5 (by decide)
  · exact callerPlain entry 6 (by decide)
  · exact callerPlain entry 7 (by decide)
  · exact callerPlain entry 8 (by decide)
  · exact callerWrite entry 9 (by decide) (eventStorage s) (by simp) 0 8 (by simp [eventStorage])
  · exact callerPlain entry 10 (by decide)
  · exact callerWrite entry 11 (by decide) (eventStorage s) (by simp) 8 8 (by simp [eventStorage])
  · exact callerWrite entry 12 (by decide) (eventStorage s) (by simp) 16 8 (by simp [eventStorage])
  · exact callerPlain entry 13 (by decide)
  · have fit : 8 + 8 ≤ (actionStorage s act).size := by
      cases act <;> simp [actionStorage] <;> omega
    have grant := callerRead entry 14 (by decide) (actionStorage s act) (by simp) 8 8 fit
    cases act <;> exact grant
  · exact callerPlain entry 15 (by decide)
  · exact callerPlain entry 16 (by decide)

private theorem childCallGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (a : Observation)
    (member : a ∈ childCallTrace s) : Grant loader s act a := by
  simp only [childCallTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact callerPlain entry 17 (by decide)
  · exact callerRead entry 18 (by decide) (context s) (by simp) 8 8 (by simp [context])
  · exact callerPlain entry 19 (by decide)
  · exact callerPlain entry 20 (by decide)

private theorem familyGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (a : Observation)
    (member : a ∈ familyCheckTrace s) : Grant loader s act a := by
  simp only [familyCheckTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact callerPlain entry 21 (by decide)
  · exact callerPlain entry 22 (by decide)

private theorem sendSetupGrant {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) (a : Observation)
    (member : a ∈ sendSetupTrace s) : Grant loader s (.send dest payload) a := by
  simp only [sendSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact callerPlain entry 23 (by decide)
  · exact callerRead entry 24 (by decide) (context s) (by simp) 0 8 (by simp [context])
  · exact callerPlain entry 25 (by decide)
  · exact callerRead entry 26 (by decide) (actionStorage s (.send dest payload)) (by simp) 48 8 (by simp [actionStorage])
  · exact callerPlain entry 27 (by decide)
  · exact callerPlain entry 28 (by decide)

private theorem eventGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (a : Observation)
    (member : a ∈ eventWriteTrace s) : Grant loader s act a := by
  simp only [eventWriteTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  subst a
  · exact callerWrite entry 34 (by decide) (eventStorage s) (by simp) 16 8 (by simp [eventStorage])

private theorem epilogueGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (a : Observation)
    (member : a ∈ epilogueTrace s) : Grant loader s act a := by
  simp only [epilogueTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact callerPlain entry 35 (by decide)
  · exact callerRead entry 36 (by decide) (frame s) (by simp) 48 16 (by simp [frame])
  · exact callerRead entry 37 (by decide) (frame s) (by simp) 32 16 (by simp [frame])
  · exact callerRead entry 38 (by decide) (frame s) (by simp) 16 16 (by simp [frame])
  · simpa using callerRead entry 39 (by decide) (frame s) (by simp) 0 16 (by simp [frame])
  · exact callerPlain entry 40 (by decide)

private theorem childInstructionGrant {loader table socket dest payload s}
    (e : Entry loader table socket (.send dest payload) s) (a : Discv5.ShellSockaddr.ARM64.Observation)
    (whereIn : a ∈ Discv5.ShellSockaddr.ARM64.MacOS.nativeTrace (atChild s)) :
    Grant loader s (.send dest payload) (.child a) := by
  have localGrant := Discv5.ShellSockaddr.ARM64.MacOS.grant_trace (childEntry e) a whereIn
  have frameMem := childFrame e
  have actionValid := e.valid (actionStorage s (.send dest payload)) (by simp)
  have stackValid := e.valid (frame s) (by simp)
  have inCode : Span (childCode s).Contains a.pc 4 := by
    intro i inside
    obtain ⟨j, fit, addr⟩ := localGrant.1 i inside
    rw [addr]
    exact Discv5.Bucket.ARM64.offset_in e.childCodeValid fit
  have codeRead : s.mem.canExec a.pc 4 = true := by
    have same (a : Address) (n : Nat) : (atChild s).mem.allPerm (·.x) a n = s.mem.allPerm (·.x) a n := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih => simp only [Memory.allPerm, frameMem.2.1, ih]
    exact (same a.pc 4).symm.trans localGrant.2.1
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
    exact ⟨⟨_, by simp, inAction⟩, same.symm.trans permission⟩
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
    exact ⟨⟨_, by simp, inFrame⟩, (same n p).symm.trans permission⟩


private theorem loaderGrant {loader table socket act s}
    (entry : Entry loader table socket act s) {base : Address} {image : List (BitVec 32)}
    (loaded : Discv5.ShellNow.ARM64.System.Loaded image base s.mem)
    (inCode : (⟨base, 4 * image.length⟩ : Region) ∈ loaderCode s.pc)
    (site : Nat) (bound : site < image.length) {read write : Option (Address × Nat)}
    (reading : AccessGranted (readRegions loader s act) s.mem.canRead read)
    (writing : AccessGranted (writeRegions s) s.mem.canWrite write) :
    Grant loader s act (.ordinary ⟨sitePC base site, read, write⟩) := by
  let region : Region := ⟨base, 4 * image.length⟩
  have inside : region ∈ executableRegions s := by simp [executableRegions, region, inCode]
  have valid := entry.valid region (List.mem_append_left _ (List.mem_append_left _ inside))
  exact ⟨⟨region, inside, offset_span valid (by change 4 * site + 4 ≤ 4 * image.length; omega)⟩,
    (loaded ⟨site, bound⟩).2.1, reading, writing⟩

private theorem loaderRead {loader table socket act s}
    (entry : Entry loader table socket act s)
    (r : Region) (member : r ∈ loaderData s.pc) (permission : s.mem.canRead r.base r.size = true) :
    AccessGranted (readRegions loader s act) s.mem.canRead (some (r.base, r.size)) := by
  have valid := entry.valid r (List.mem_append_left _ (List.mem_append_right _ member))
  simpa using grantedAt (List.mem_append_right _ member) valid 0 r.size (by omega)
    (by simpa using permission)

private theorem stubGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (name : Import) (a : Observation)
    (member : a ∈ stubTrace s.pc name) : Grant loader s act a := by
  have inCode : (⟨stubPC s.pc name, 4 * (stubWords name).length⟩ : Region) ∈ loaderCode s.pc := by
    cases name <;> simp [loaderCode, stubWords]
  have inData : (⟨lazySlot s.pc name, 8⟩ : Region) ∈ loaderData s.pc := by
    cases name <;> simp [loaderData]
  have reading := loaderRead entry _ inData (entry.slotRead name)
  simp only [stubTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact loaderGrant entry (entry.stub name) inCode 0 (by cases name <;> decide) noAccess noAccess
  · exact loaderGrant entry (entry.stub name) inCode 1 (by cases name <;> decide) reading noAccess
  · exact loaderGrant entry (entry.stub name) inCode 2 (by cases name <;> decide) noAccess noAccess

private theorem helperGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (name : Import) (a : Observation)
    (member : a ∈ helperTrace s.pc name) : Grant loader s act a := by
  have inCode : (⟨helperPC s.pc name, 4 * ((helperWords name).take 2).length⟩ : Region) ∈ loaderCode s.pc := by
    cases name <;> simp [loaderCode, helperWords]
  have inData : (⟨helperPC s.pc name + 8, 4⟩ : Region) ∈ loaderData s.pc := by
    cases name <;> simp [loaderData]
  have reading := loaderRead entry _ inData (entry.indexRead name)
  simp only [helperTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact loaderGrant entry (entry.helper name) inCode 0 (by cases name <;> decide) reading noAccess
  · exact loaderGrant entry (entry.helper name) inCode 1 (by cases name <;> decide) noAccess noAccess

private theorem commonGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (name : Import)
    (unresolved : loader.binding name = .unresolved) (a : Observation)
    (member : a ∈ commonTrace s) : Grant loader s act a := by
  have inCode : (⟨commonPC s.pc, 4 * commonWords.length⟩ : Region) ∈ loaderCode s.pc := by
    simp [loaderCode, commonWords]
  have inData : (⟨binderSlot s.pc, 8⟩ : Region) ∈ loaderData s.pc := by simp [loaderData]
  have reading := loaderRead entry _ inData entry.binderRead
  have writable : (helperStack s) ∈ writeRegions s := by simp [writeRegions]
  have writing : AccessGranted (writeRegions s) s.mem.canWrite (some ((helperStack s).base, 16)) := by
    have valid := entry.valid (helperStack s) (by simp)
    simpa using grantedAt writable valid 0 16 (by simp [helperStack])
      (by simpa using entry.helperWrite name unresolved)
  simp only [commonTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact loaderGrant entry entry.common inCode 0 (by decide) noAccess noAccess
  · exact loaderGrant entry entry.common inCode 1 (by decide) noAccess noAccess
  · exact loaderGrant entry entry.common inCode 2 (by decide) noAccess writing
  · exact loaderGrant entry entry.common inCode 3 (by decide) noAccess noAccess
  · exact loaderGrant entry entry.common inCode 4 (by decide) reading noAccess
  · exact loaderGrant entry entry.common inCode 5 (by decide) noAccess noAccess

private theorem importGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (name : Import) (a : Observation)
    (member : a ∈ importTrace loader s name) : Grant loader s act a := by
  unfold importTrace at member
  rcases List.mem_append.mp member with stub | rest
  · exact stubGrant entry name a stub
  cases binding : loader.binding name
  · simp only [binding, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at rest
    rcases rest with (helper | common) | rfl
    · exact helperGrant entry name a helper
    · exact commonGrant entry name binding a common
    · exact ⟨rfl, rfl, (entry.executableReturns loader.binder (by simp)).2.1,
        rfl, entry.helperRead name binding, rfl, binding, entry.slotWrite name binding⟩
  · simp [binding] at rest


private theorem callerTraceGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (a : Observation)
    (member : a ∈ callerTrace s) : Grant loader s act a := by
  rcases List.mem_append.mp member with setup | preamble
  · exact setupGrant entry a setup
  · exact preambleGrant entry a preamble

private theorem childTraceGrant {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) (a : Observation)
    (member : a ∈ (canonicalChild s).map Observation.child) :
    Grant loader s (.send dest payload) a := by
  obtain ⟨observed, seen, rfl⟩ := List.mem_map.mp member
  exact childInstructionGrant entry observed seen

private theorem boundaryTraceGrant {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) (a : Observation)
    (member : a ∈ boundaryTrace loader s (canonicalChild s)) :
    Grant loader s (.send dest payload) a := by
  unfold boundaryTrace at member
  rcases List.mem_append.mp member with before | after
  · simp only [List.mem_append] at before
    rcases before with (((setup | preamble) | call) | child)
    · exact setupGrant entry a setup
    · exact preambleGrant entry a preamble
    · exact childCallGrant entry a call
    · exact childTraceGrant entry a child
  · rcases List.mem_append.mp after with ordinary | loaderEvent
    · simp only [List.mem_append, List.mem_singleton] at ordinary
      rcases ordinary with (family | args) | rfl
      · exact familyGrant entry a family
      · exact sendSetupGrant entry a args
      · exact callerPlain entry 29 (by decide)
    · exact importGrant entry .sendto a loaderEvent

private theorem nativeCallGrant {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) :
    Grant loader s (.send dest payload) (.send (loader.api .sendto)
      (nativeCall socket s payload.length (sockaddr .macos socket.family dest).length)) := by
  let n := (sockaddr .macos socket.family dest).length
  have lengthBound : n ≤ 32 := layoutBound socket dest
  have payloadBound : payload.length < 2^64 := by have h := entry.wellFormed.2; omega
  have actionValid := entry.validData (actionStorage s (.send dest payload)) (by simp)
  have frameValid := entry.validData (frame s) (by simp)
  have stable : MemoryFrame loader s s := MemoryFrame.same rfl
  have actionRead := read_permission stable (entry.read (actionStorage s (.send dest payload)) (by simp))
    (off := 56) (width := payload.length) (by simp [actionStorage])
  have frameRead := read_permission stable (entry.read (frame s) (by simp))
    (off := 64) (width := n) (by change 64 + n ≤ 192; omega)
  have reads := entry.executableReturns (loader.api .sendto) (by simp)
  change _ ∧ _ ∧
    Span (actionStorage s (.send dest payload)).Contains (s.readReg64 .x1 + 56#64) (BitVec.ofNat 64 payload.length).toNat ∧
    Span (frame s).Contains (sockaddrAddress s) (BitVec.ofNat 32 n).toNat ∧
    (nativeCall socket s payload.length n).Permitted s.mem ∧ _
  have nFits : n < 2^32 := by omega
  simp only [SendCall.Permitted, nativeCall, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt payloadBound, Nat.mod_eq_of_lt nFits]
  exact ⟨trivial, reads.2.1, offset_span actionValid (off := 56) (by simp [actionStorage]),
    offset_span frameValid (off := 64) (by change 64 + n ≤ 192; omega), ⟨trivial, actionRead, frameRead⟩,
    entry.write (errnoStorage loader) (by simp)⟩

private theorem errnoReadGrant {loader table socket act s} (entry : Entry loader table socket act s) :
    Grant loader s act (.ordinary ⟨sitePC s.pc 32, some (loader.threadErrno, 4), none⟩) := by
  have region : errnoStorage loader ∈ readRegions loader s act := by simp [readRegions]
  have valid := entry.valid (errnoStorage loader) (by simp)
  have reading : AccessGranted (readRegions loader s act) s.mem.canRead (some (loader.threadErrno, 4)) := by
    simpa [errnoStorage] using grantedAt region valid 0 4 (by simp [errnoStorage])
      (by simpa [errnoStorage] using entry.read (errnoStorage loader) (by simp))
  exact callerGrant entry 32 (by decide) reading noAccess

theorem expectedTraceGrant {loader table socket act s}
    (entry : Entry loader table socket act s) (completion : Completion) (a : Observation)
    (member : a ∈ expectedTrace loader s socket act completion) : Grant loader s act a := by
  cases act with
  | other kind =>
    simp only [expectedTrace, kindRejectedTrace, List.mem_append] at member
    rcases member with (caller | event) | epilogue
    · exact callerTraceGrant entry a caller
    · exact eventGrant entry a event
    · exact epilogueGrant entry a epilogue
  | send dest payload =>
    by_cases empty : (sockaddr .macos socket.family dest).length = 0
    · simp only [expectedTrace, if_pos empty, familyRejectedTrace, List.mem_append] at member
      rcases member with ((((caller | call) | child) | family) | event) | epilogue
      · exact callerTraceGrant entry a caller
      · exact childCallGrant entry a call
      · exact childTraceGrant entry a child
      · exact familyGrant entry a family
      · exact eventGrant entry a event
      · exact epilogueGrant entry a epilogue
    · cases completion with
      | accepted n =>
        simp only [expectedTrace, if_neg empty, acceptedTrace, List.mem_append, List.mem_singleton] at member
        rcases member with ((beforeCall | rfl) | rfl) | tail
        · exact boundaryTraceGrant entry a beforeCall
        · exact nativeCallGrant entry
        · exact callerPlain entry 30 (by decide)
        · exact epilogueGrant entry a tail
      | rejected error =>
        simp only [expectedTrace, if_neg empty, failedTrace, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with (((((((beforeCall | rfl) | rfl) | rfl) | importPath) | rfl) |
          (rfl | rfl)) | event) | tail
        · exact boundaryTraceGrant entry a beforeCall
        · exact nativeCallGrant entry
        · exact callerPlain entry 30 (by decide)
        · exact callerPlain entry 31 (by decide)
        · exact importGrant entry .errno a importPath
        · exact ⟨rfl, rfl, (entry.executableReturns (loader.api .errno) (by simp)).2.1,
            entry.read (errnoStorage loader) (by simp)⟩
        · exact errnoReadGrant entry
        · exact callerPlain entry 33 (by decide)
        · exact eventGrant entry a event
        · exact epilogueGrant entry a tail

theorem cancellationTraceGrant {loader table socket dest payload s trace timing env}
    (entry : Entry loader table socket (.send dest payload) s)
    (terminal : Terminal loader env socket dest payload s timing trace timing.effects)
    (a : Observation) (member : a ∈ trace) : Grant loader s (.send dest payload) a := by
  cases terminal with
  | transfer issued bound =>
    rcases List.mem_append.mp member with beforeCall | native
    · rw [issued.canonical] at beforeCall
      exact boundaryTraceGrant entry a beforeCall
    · simp only [List.mem_singleton] at native
      rw [native, issued.target, issued.args]
      exact nativeCallGrant entry

end Discv5.ShellSend.ARM64.MacOS
