import Proofs.Discv5ShellSendARM64MacOSAuthority

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000

def covers (regions : List Region) (a : Address) : Prop :=
  ∃ r ∈ regions, r.Contains a

def inputRegions (loader : Loader) (s : State) (act : Action) : List Region :=
  executableRegions s ++ readRegions loader s act

def outputRegions (loader : Loader) (s : State) : List Region :=
  writeRegions s ++ [errnoStorage loader] ++
    (([Import.sendto, Import.errno].filter (fun name => loader.binding name == .unresolved)).map
      (fun name => ⟨lazySlot s.pc name, 8⟩))

def Accesses (first : Address) (width : Nat) (a : Address) : Prop :=
  ∃ i < width, a = first + BitVec.ofNat 64 i

def optionalAccess (access : Option (Address × Nat)) (a : Address) : Prop :=
  ∃ first width, access = some (first, width) ∧ Accesses first width a

def readsByte : Observation → Address → Prop
  | .ordinary o | .child o => fun a => Accesses o.pc 4 a ∨ optionalAccess o.read a
  | .send _ call => fun a =>
    Accesses call.payloadAddress call.payloadLength.toNat a ∨
    Accesses call.destinationAddress call.destinationLength.toNat a
  | .bind _ _ _ sp _ => Accesses sp 16
  | .errno _ slot => Accesses slot 4

def writesByte (loader : Loader) : Observation → Address → Prop
  | .ordinary o | .child o => optionalAccess o.write
  | .send _ _ => Accesses loader.threadErrno 4
  | .bind _ _ _ _ slot => Accesses slot 8
  | .errno _ _ => fun _ => False

private theorem containsAccess {r : Region} {first : Address} {width : Nat} {a : Address}
    (span : Span r.Contains first width) (read : Accesses first width a) : r.Contains a := by
  obtain ⟨i, within, rfl⟩ := read
  exact span i within

private theorem coverAccess {regions permit obs a}
    (grant : AccessGranted regions permit obs) (read : optionalAccess obs a) :
    covers regions a := by
  obtain ⟨first, width, access, edge⟩ := read
  obtain ⟨⟨r, member, span⟩, _⟩ := grant first width access
  exact ⟨r, member, containsAccess span edge⟩

private theorem cover_append_left {a : Address} {l : List Region} (r : List Region)
    (inside : covers l a) : covers (l ++ r) a := by
  obtain ⟨region, member, atRegion⟩ := inside
  exact ⟨region, List.mem_append_left _ member, atRegion⟩

private theorem cover_append_right {a : Address} {r : List Region} (l : List Region)
    (inside : covers r a) : covers (l ++ r) a := by
  obtain ⟨region, member, atRegion⟩ := inside
  exact ⟨region, List.mem_append_right _ member, atRegion⟩

theorem grantedRead {loader table socket act s obs a}
    (entry : Entry loader table socket act s) (grant : Grant loader s act obs)
    (reading : readsByte obs a) : covers (inputRegions loader s act) a := by
  cases obs with
  | ordinary o =>
    rcases reading with text | data
    · obtain ⟨r, member, span⟩ := grant.1
      exact cover_append_left _ ⟨r, member, containsAccess span text⟩
    · exact cover_append_right _ (coverAccess grant.2.2.1 data)
  | child o =>
    rcases reading with text | data
    · exact cover_append_left _ ⟨childCode s, by simp [executableRegions], containsAccess grant.1 text⟩
    · obtain ⟨r, member, inside⟩ := coverAccess grant.2.2.1 data
      simp only [List.mem_singleton] at member
      subst r
      exact cover_append_right _ ⟨actionStorage s act, by simp [readRegions], inside⟩
  | send target call =>
    rcases reading with payload | destination
    · exact cover_append_right _ ⟨actionStorage s act, by simp [readRegions], containsAccess grant.2.2.1 payload⟩
    · exact cover_append_right _ ⟨frame s, by simp [readRegions], containsAccess grant.2.2.2.1 destination⟩
  | bind target name index sp slot =>
    change Accesses sp 16 a at reading
    rw [grant.2.2.2.1] at reading
    obtain ⟨i, fit, rfl⟩ := reading
    exact cover_append_right _ ⟨helperStack s, by simp [readRegions],
      Discv5.Bucket.ARM64.offset_in (entry.valid _ (by simp)) fit⟩
  | errno target slot =>
    change Accesses slot 4 a at reading
    rw [grant.2.1] at reading
    obtain ⟨i, fit, rfl⟩ := reading
    exact cover_append_right _ ⟨errnoStorage loader, by simp [readRegions],
      Discv5.Bucket.ARM64.offset_in (entry.valid _ (by simp)) fit⟩

theorem grantedWrite {loader table socket act s obs a}
    (entry : Entry loader table socket act s) (grant : Grant loader s act obs)
    (writing : writesByte loader obs a) : covers (outputRegions loader s) a := by
  cases obs with
  | ordinary o =>
    exact cover_append_left _ (cover_append_left _ (coverAccess grant.2.2.2 writing))
  | child o =>
    obtain ⟨r, member, inside⟩ := coverAccess grant.2.2.2 writing
    simp only [List.mem_singleton] at member
    subst r
    exact cover_append_left _ (cover_append_left _ ⟨frame s, by simp [writeRegions], inside⟩)
  | send target call =>
    obtain ⟨i, fit, rfl⟩ := writing
    exact cover_append_left _ (cover_append_right _ ⟨errnoStorage loader, by simp,
      Discv5.Bucket.ARM64.offset_in (entry.valid _ (by simp)) fit⟩)
  | bind target name index sp slot =>
    change Accesses slot 8 a at writing
    rcases grant with ⟨_, _, _, _, _, rfl, binding, _⟩
    obtain ⟨i, fit, rfl⟩ := writing
    let region : Region := ⟨lazySlot s.pc name, 8⟩
    have valid : region.Valid := by
      apply entry.valid
      cases name <;> simp [loaderData, region]
    apply cover_append_right (writeRegions s ++ [errnoStorage loader])
    exact ⟨region, List.mem_map.mpr ⟨name, List.mem_filter.mpr
      ⟨by cases name <;> simp, by simp [binding]⟩, rfl⟩,
      Discv5.Bucket.ARM64.offset_in valid fit⟩
  | errno => exact False.elim writing

def Compatible (loader peer : Loader) (s u : State) (act next : Action) : Prop :=
  ∀ a, (covers (outputRegions loader s) a →
      ¬covers (inputRegions peer u next) a ∧ ¬covers (outputRegions peer u) a) ∧
    (covers (outputRegions peer u) a → ¬covers (inputRegions loader s act) a)

theorem compatibleObservations {loader peer table peerTable socket other act next s u obs otherObs}
    (entry : Entry loader table socket act s) (peerEntry : Entry peer peerTable other next u)
    (compat : Compatible loader peer s u act next)
    (left : Grant loader s act obs) (right : Grant peer u next otherObs) :
    ∀ a, (writesByte loader obs a → ¬readsByte otherObs a ∧ ¬writesByte peer otherObs a) ∧
      (writesByte peer otherObs a → ¬readsByte obs a) := by
  intro a
  exact ⟨fun writes =>
    let absent := (compat a).1 (grantedWrite entry left writes)
    ⟨fun read => absent.1 (grantedRead peerEntry right read),
      fun writes' => absent.2 (grantedWrite peerEntry right writes')⟩,
    fun writes read => (compat a).2 (grantedWrite peerEntry right writes) (grantedRead entry left read)⟩


/-- All reachable observations of a returning invocation and a cancelled
peer have the same byte separation at every pair of prefix lengths. The
loader must synchronize shared unresolved lazy slots separately. -/
theorem returningCancelledPrefixes {loader peer table peerTable socket other act dest payload
    s u t trace effects phase cancelled timing}
    {env otherEnv : Environment}
    (entry : Entry loader table socket act s)
    (peerEntry : Entry peer peerTable other (.send dest payload) u)
    (ready : env.Ready socket act) (compat : Compatible loader peer s u act (.send dest payload))
    (run : Replay env loader s.pc (continuation s) .idle s trace effects phase t)
    (returned : t.pc = continuation s)
    (terminal : Terminal peer otherEnv other dest payload u timing cancelled timing.effects) :
    ∀ n m obs otherObs, obs ∈ trace.take n → otherObs ∈ cancelled.take m →
      ∀ a, (writesByte loader obs a → ¬readsByte otherObs a ∧ ¬writesByte peer otherObs a) ∧
        (writesByte peer otherObs a → ¬readsByte obs a) := by
  obtain ⟨event, completion, result, bound, canonical⟩ := returnedCanonical entry ready run returned
  intro n m obs otherObs seen peerSeen
  have inTrace := List.mem_of_mem_take seen
  rw [canonical] at inTrace
  exact compatibleObservations entry peerEntry compat
    (expectedTraceGrant entry env.completion obs inTrace)
    (cancellationTraceGrant peerEntry terminal otherObs (List.mem_of_mem_take peerSeen))

end Discv5.ShellSend.ARM64.MacOS
