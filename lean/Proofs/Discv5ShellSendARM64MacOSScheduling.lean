import Proofs.Discv5ShellSendARM64MacOSChildPeer

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)
open Discv5.ShellSend.ARM64.Windows (Away permPatch fetchPatch)
open Discv5.ShellSockaddr.ARM64 (Segment Completed)

set_option maxRecDepth 6500

theorem callerExact {loader table socket act s u} (entry : Entry loader table socket act s)
    (stable : StableText s u) (site : Site) (pc : u.pc = sitePC s.pc site.val) {ins : Instr}
    (fetched : (program s.pc).fetchMem u.mem u.pc = some ins) :
    ins = instructions[site.val]! := by
  have loaded : ImageLoaded s.pc u.mem := by
    intro i
    obtain ⟨aligned, run, bits⟩ := entry.image i
    have same (j : Nat) (within : j < 4) :
        u.mem.cells (sitePC s.pc i.val + BitVec.ofNat 64 j) =
          s.mem.cells (sitePC s.pc i.val + BitVec.ofNat 64 j) :=
      stable _ ⟨code s, by simp [executableRegions], offset_span entry.codeValid
        (off := 4 * i.val) (width := 4) (by change 4 * i.val + 4 ≤ 164; have := i.isLt; omega) j within⟩
    exact ⟨aligned, (allPerm_same _ _ _ same).trans run, (read32_same _ same).trans bits⟩
  have model := fetch_at loaded site
  rw [← pc, fetched] at model
  exact Option.some.inj model

private theorem loaderKnownWithin {loader table socket act s u} (entry : Entry loader table socket act s)
    (stable : StableText s u) {address : Address} {raw : List (BitVec 32)} {ins : Instr}
    (region : (⟨address, 4 * raw.length⟩ : Region) ∈ loaderCode s.pc)
    (inside : (⟨address, 4 * raw.length⟩ : Region).Contains u.pc)
    (loaded : Discv5.ShellNow.ARM64.System.Loaded raw address s.mem)
    {known : Instr → Prop} (all : ∀ i : Fin raw.length, ∃ k, decode raw[i.val] = some k ∧ known k)
    (fetched : (program s.pc).fetchMem u.mem u.pc = some ins) :
    known ins := by
  let r : Region := ⟨address, 4 * raw.length⟩
  have member : r ∈ executableRegions s := by simp [executableRegions, r, region]
  have valid := entry.valid r (List.mem_append_left _ (List.mem_append_left _ member))
  have npos : 0 < raw.length := by
    have le := inside.1
    have lt := inside.2
    change address.toNat ≤ u.pc.toNat at le
    change u.pc.toNat < address.toNat + 4*raw.length at lt
    omega
  have alignBase := (loaded ⟨0, npos⟩).1
  change (address + 0#64).toNat % 4 = 0 at alignBase
  rw [BitVec.add_zero] at alignBase
  have alignPC : u.pc.toNat % 4 = 0 := by
    by_cases aligned : u.pc.toNat % 4 = 0
    · exact aligned
    · simp [Program.fetchMem, aligned] at fetched
  let n := u.pc.toNat - address.toNat
  have le := inside.1
  have lt := inside.2
  change address.toNat ≤ u.pc.toNat at le
  change u.pc.toNat < address.toNat + 4 * raw.length at lt
  have nlt : n < 4 * raw.length := by dsimp [n]; omega
  have multiple : 4 * (n / 4) = n := by dsimp [n]; omega
  let i : Fin raw.length := ⟨n/4, by omega⟩
  have pc : sitePC address i.val = u.pc := by
    change address + BitVec.ofNat 64 (4 * (n/4)) = _
    rw [multiple]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [n]; omega : n < 2^64)]
    have sum : address.toNat + n = u.pc.toNat := by dsimp [n]; omega
    rw [sum, Nat.mod_eq_of_lt u.pc.isLt]
  have same (j : Nat) (within : j < 4) :
      u.mem.cells (sitePC address i.val + BitVec.ofNat 64 j) =
        s.mem.cells (sitePC address i.val + BitVec.ofNat 64 j) :=
    stable _ ⟨r, member, offset_span valid (off := 4 * i.val) (width := 4)
      (by change 4 * i.val + 4 ≤ 4 * raw.length; have := i.isLt; omega) j within⟩
  obtain ⟨aligned, executable, bits⟩ := loaded i
  have canExec := (allPerm_same _ _ _ same).trans executable
  change (sitePC address i.val).toNat % 4 = 0 at aligned
  change u.mem.canExec (sitePC address i.val) 4 = true at canExec
  have word := (read32_same _ same).trans bits
  obtain ⟨k, code, known⟩ := all i
  have checked : (program s.pc).fetchMem u.mem (sitePC address i.val) = some k := by
    have absent : (program s.pc).externAt? (sitePC address i.val) = none := rfl
    simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
      aligned, ne_self_iff_false, canExec, Bool.not_true, word, code]
  rw [pc, fetched] at checked
  exact (Option.some.inj checked).symm ▸ known

private theorem supportedRawStub (name : Import) :
    ∀ i : Fin (stubWords name).length, ∃ k ∈ stubInstructions name, decode (stubWords name)[i.val] = some k ∧ admits k = true := by
  cases name <;> decide +kernel

private theorem supportedRawHelper (name : Import) :
    ∀ i : Fin ((helperWords name).take 2).length, ∃ k ∈ helperInstructions name,
      decode ((helperWords name).take 2)[i.val] = some k ∧ admits k = true := by
  cases name <;> decide +kernel

private theorem supportedRawCommon :
    ∀ i : Fin commonWords.length, ∃ k ∈ commonInstructions, decode commonWords[i.val] = some k ∧ admits k = true := by
  decide +kernel

def loaderInstructions : List Instr :=
  stubInstructions .sendto ++ stubInstructions .errno ++ helperInstructions .sendto ++
    helperInstructions .errno ++ commonInstructions

theorem loaderMember {loader table socket act s u} (entry : Entry loader table socket act s)
    (stable : StableText s u) {r : Region} (member : r ∈ loaderCode s.pc) (inside : r.Contains u.pc) {ins : Instr}
    (fetched : (program s.pc).fetchMem u.mem u.pc = some ins) :
    ins ∈ loaderInstructions := by
  have stub (name : Import) (inside : (⟨stubPC s.pc name, 12⟩ : Region).Contains u.pc) :
      ins ∈ loaderInstructions := by
    apply loaderKnownWithin entry stable (by cases name <;> simp [loaderCode, stubWords])
      (by cases name <;> exact inside) (entry.stub name) _ fetched
    intro i
    obtain ⟨k, member, decoded, _⟩ := supportedRawStub name i
    exact ⟨k, decoded, by cases name <;> simp_all only [loaderInstructions, List.mem_append, true_or, or_true]⟩
  have helper (name : Import) (inside : (⟨helperPC s.pc name, 8⟩ : Region).Contains u.pc) :
      ins ∈ loaderInstructions := by
    apply loaderKnownWithin entry stable (by cases name <;> simp [loaderCode, helperWords])
      (by cases name <;> exact inside) (entry.helper name) _ fetched
    intro i
    obtain ⟨k, member, decoded, _⟩ := supportedRawHelper name i
    exact ⟨k, decoded, by cases name <;> simp_all only [loaderInstructions, List.mem_append, true_or, or_true]⟩
  simp only [loaderCode, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact stub .sendto inside
  · exact stub .errno inside
  · exact helper .sendto inside
  · exact helper .errno inside
  · apply loaderKnownWithin entry stable (by simp [loaderCode, commonWords]) inside entry.common _ fetched
    intro i
    obtain ⟨k, member, decoded, _⟩ := supportedRawCommon i
    exact ⟨k, decoded, List.mem_append_right _ member⟩

theorem loaderAdmits (ins : Instr) (member : ins ∈ loaderInstructions) : admits ins = true := by
  have all : loaderInstructions.all admits = true := by decide +kernel
  exact List.all_eq_true.mp all ins member

private theorem observationPC (ins : Instr) (s : State) : (observe ins s).pc = s.pc := by
  unfold observe
  split
  · rfl
  · unfold Discv5.ShellSockaddr.ARM64.observe
    split <;> rfl

private theorem ordinaryKeeps (p : Program) (s : State) (a : Address) (ins : Instr)
    (known : admits ins = true) (away : Away a (observe ins s).write) :
    (p.evalInst ins s).mem.cells a = s.mem.cells a := by
  cases ins
  case ldrLit w signed rt off =>
    cases w <;> cases signed <;> try contradiction
    change (State.mem (if !s.mem.canRead (s.pc + off) 4 then _ else _)).cells a = s.mem.cells a
    split <;> rfl
  case tbz w nonzero r bit off =>
    change (if (s.readReg64 r).getLsbD bit == nonzero then s.setPC (s.pc + off)
      else s.advancePC).mem.cells a = s.mem.cells a
    split <;> rfl
  all_goals exact Discv5.ShellSend.ARM64.Windows.ordinaryKeep p s a _ known away

theorem ordinaryText {loader table socket act s u}
    (entry : Entry loader table socket act s) (stable : StableText s u)
    (ins : Instr) (known : admits ins = true)
    (grant : Grant loader s act (.ordinary (observe ins u))) :
    StableText s ((program s.pc).evalInst ins u) := by
  intro p inside
  refine (ordinaryKeeps _ u p ins known ?_).trans (stable p inside)
  intro first width eq i fit same
  obtain ⟨⟨r, member, span⟩, _⟩ := grant.2.2.2 first width eq
  obtain ⟨text, inText, there⟩ := inside
  have owns : r ∈ [frame s, helperStack s, eventStorage s, errnoStorage loader] := by
    simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp
  exact entry.disjointWrites r owns text (List.mem_append_left _ (List.mem_append_left _ inText))
    p there (same ▸ span i fit)

theorem ordinaryPeer {loader table socket act s u}
    (entry : Entry loader table socket act s) (stable : StableText s u)
    (ins : Instr) (known : admits ins = true)
    (grant : Grant loader s act (.ordinary (observe ins u))) {a : Address}
    (peer : PeerByte loader s act a) (b : BitVec 8) :
    StableText s ((program s.pc).evalInst ins u) ∧
      (program s.pc).fetchMem (patch u a b).mem (patch u a b).pc = (program s.pc).fetchMem u.mem u.pc ∧
      (program s.pc).evalInst ins (patch u a b) = patch ((program s.pc).evalInst ins u) a b := by
  have read : Away a (observe ins u).read := by
    intro first width eq i fit same
    exact peer.1 (grantedRead entry grant (.inr ⟨first, width, eq, i, fit, same.symm⟩))
  have write : Away a (observe ins u).write := by
    intro first width eq i fit same
    exact peer.2 (grantedWrite entry grant ⟨first, width, eq, i, fit, same.symm⟩)
  refine ⟨ordinaryText entry stable ins known grant, fetchPatch _ u a b ?_, evalPatch _ u a b ins known read write⟩
  · intro i fit eq
    exact peer.1 (grantedRead entry grant (.inl ⟨i, fit, by rw [observationPC, eq]⟩))

theorem completedToSegment {base stop s t events}
    (run : Completed .macos base stop s events t) : Segment .macos base stop s events t := by
  induction run with
  | returned => exact .nil _
  | next live inside fetch _ ih => exact .next live inside fetch ih

private theorem completedAtReturn {base stop s t events}
    (run : Completed .macos base stop s events t) : t.pc = stop := by
  induction run with
  | returned found => exact found
  | next _ _ _ _ ih => exact ih

theorem bindText {loader table socket act s u}
    (entry : Entry loader table socket act s) (stable : StableText s u) (env : Environment) (name : Import) :
    StableText s (boundReturn s.pc loader env name u) := by
  intro a ⟨r, member, inside⟩
  refine (Discv5.Bucket.ARM64.write64_outside _ _ _ _ ?_).trans (stable a ⟨r, member, inside⟩)
  rintro ⟨i, fit, eq⟩
  let slot : Region := ⟨lazySlot s.pc name, 8⟩
  have valid : slot.Valid := by
    apply entry.valid
    cases name <;> simp [loaderData, slot]
  have within := Discv5.Bucket.ARM64.offset_in valid (show i < slot.size from fit)
  apply entry.slotsApart r (List.mem_append_left _ member) name a inside
  rw [eq]
  exact within

theorem sendText {loader table socket act s u}
    (entry : Entry loader table socket act s) (stable : StableText s u) (env : Environment) :
    StableText s (sendReturn loader env u) := by
  unfold sendReturn
  split
  · exact stable
  · rename_i error _
    intro a ⟨r, member, inside⟩
    have noOverlap (i : Nat) (fit : i < 4) : loader.threadErrno + BitVec.ofNat 64 i ≠ a := by
      intro eq
      have region := Discv5.Bucket.ARM64.offset_in (entry.valid (errnoStorage loader) (by simp))
        (show i < (errnoStorage loader).size from fit)
      exact entry.disjointWrites (errnoStorage loader) (by simp) r
        (List.mem_append_left _ (List.mem_append_left _ member)) a inside (eq ▸ region)
    change (u.mem.write32 loader.threadErrno error.toBitVec).cells a = s.mem.cells a
    rw [Discv5.ENREndpoint.ARM64.write32_bytes]
    exact (Discv5.Copy.ARM64.writeBytes_outside _ _ _ _ (by
      rintro ⟨i, fit, eq⟩
      exact noOverlap i fit eq.symm)).trans (stable a ⟨r, member, inside⟩)


private theorem patchPermissions (s : State) (a : Address) (b : BitVec 8) (call : SendCall)
    (allowed : call.Permitted s.mem)
    (payload : ∀ i < call.payloadLength.toNat, call.payloadAddress + BitVec.ofNat 64 i ≠ a)
    (destination : ∀ i < call.destinationLength.toNat, call.destinationAddress + BitVec.ofNat 64 i ≠ a) :
    call.Permitted (patch s a b).mem :=
  ⟨allowed.1,
    (Discv5.ENREndpoint.ARM64.canRead_same _ _ (Discv5.ShellSend.ARM64.Windows.cellsPatch _ _ _ b _ payload)).trans allowed.2.1,
    (Discv5.ENREndpoint.ARM64.canRead_same _ _ (Discv5.ShellSend.ARM64.Windows.cellsPatch _ _ _ b _ destination)).trans allowed.2.2⟩

theorem replayPeer {loader table socket act s u t events effects phase final a}
    {env : Environment} (entry : Entry loader table socket act s) (peer : PeerByte loader s act a)
    (byte : BitVec 8) (stable : StableText s u)
    (run : Replay env loader s.pc (continuation s) phase u events effects final t)
    (authority : ∀ e ∈ events, Grant loader s act e) :
    StableText s t ∧ Replay env loader s.pc (continuation s) phase
      (patch u a byte) events effects final (patch t a byte) := by
  induction run with
  | done => exact ⟨stable, .done _ _⟩
  | @step _ _ current _ _ _ ins site live away position found rest ih =>
    have known := (callerExact entry stable site position found).symm ▸ supportedCaller site
    obtain ⟨nextStable, fetch, execute⟩ := ordinaryPeer entry stable ins known
      (authority _ List.mem_cons_self) peer byte
    obtain ⟨finishStable, suffix⟩ := ih nextStable (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    refine ⟨finishStable, ?_⟩
    rw [← observePatch ins current a byte]
    exact .step site live away position (fetch.trans found) (execute ▸ suffix)
  | @loaderStep _ _ current _ _ _ ins region live away member inside found rest ih =>
    have known := loaderAdmits ins (loaderMember entry stable member inside found)
    obtain ⟨nextStable, fetch, execute⟩ := ordinaryPeer entry stable ins known
      (authority _ List.mem_cons_self) peer byte
    obtain ⟨finishStable, suffix⟩ := ih nextStable (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    refine ⟨finishStable, ?_⟩
    rw [← observePatch ins current a byte]
    exact .loaderStep region live away member inside (fetch.trans found) (execute ▸ suffix)
  | @child _ _ current mid _ childEvents later _ pc away childRun rest ih =>
    have childAuthority : ∀ e ∈ childEvents, Grant loader s act (.child e) := by
      intro e seen
      exact authority _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, seen, rfl⟩))
    obtain ⟨nextStable, childReplayed⟩ := childSegmentPeer entry peer byte stable
      (completedToSegment childRun) childAuthority
    obtain ⟨finishStable, suffix⟩ := ih nextStable (fun e seen => authority e (List.mem_append_right _ seen))
    have childRet : mid.pc = childReturn s.pc := completedAtReturn childRun
    change (patch mid a byte).pc = childReturn s.pc at childRet
    exact ⟨finishStable, .child pc away (childReplayed.finish childRet) suffix⟩
  | @bind _ _ current _ _ _ name live away target args rest ih =>
    let event := Observation.bind current.pc name (bindIndex name) current.sp (lazySlot s.pc name)
    have grant : Grant loader s act event := authority _ List.mem_cons_self
    have stack (i : Nat) (fit : i < 16) : current.sp + BitVec.ofNat 64 i ≠ a :=
      fun eq => peer.1 (grantedRead entry grant ⟨i, fit, eq.symm⟩)
    have slot (i : Nat) (fit : i < 8) : lazySlot s.pc name + BitVec.ofNat 64 i ≠ a :=
      fun eq => peer.2 (grantedWrite entry grant ⟨i, fit, eq.symm⟩)
    obtain ⟨finishStable, suffix⟩ := ih (bindText entry stable env name)
      (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    exact ⟨finishStable, .bind name live away target (bindArgumentsPatch byte args stack)
      (boundReturnPatch _ loader env name current a byte slot ▸ suffix)⟩
  | @send current _ _ _ _ live away target link allowed tls rest ih =>
    let event := Observation.send current.pc (arguments current)
    have grant : Grant loader s act event := authority _ List.mem_cons_self
    have payload (i : Nat) (fit : i < (arguments current).payloadLength.toNat) :
        (arguments current).payloadAddress + BitVec.ofNat 64 i ≠ a :=
      fun eq => peer.1 (grantedRead entry grant (.inl ⟨i, fit, eq.symm⟩))
    have destination (i : Nat) (fit : i < (arguments current).destinationLength.toNat) :
        (arguments current).destinationAddress + BitVec.ofNat 64 i ≠ a :=
      fun eq => peer.1 (grantedRead entry grant (.inr ⟨i, fit, eq.symm⟩))
    have err (i : Nat) (fit : i < 4) : loader.threadErrno + BitVec.ofNat 64 i ≠ a :=
      fun eq => peer.2 (grantedWrite entry grant ⟨i, fit, eq.symm⟩)
    obtain ⟨finishStable, suffix⟩ := ih (sendText entry stable env) (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    have effect := transferredPatch env.completion current a byte payload destination
    refine ⟨finishStable, ?_⟩
    rw [← effect]
    have writable : errorAfter env.completion = .pending → (patch current a byte).mem.canWrite loader.threadErrno 4 = true := by
      intro pending
      change (current.mem.write8 a byte).allPerm (fun p => p.w && !p.x) loader.threadErrno 4 = true
      rw [permPatch]
      exact tls pending
    exact .send live away target link (patchPermissions current a byte _ allowed payload destination) writable
      (sendReturnPatch loader env current a byte err ▸ suffix)
  | @errno current _ _ _ _ live away target link rest ih =>
    obtain ⟨finishStable, suffix⟩ := ih stable (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    exact ⟨finishStable, .errno live away target link suffix⟩

theorem returningPeers {loader table socket act s mid t before after first later phase final}
    {env : Environment}
    (entry : Entry loader table socket act s) (ready : env.Ready socket act)
    (prefixRun : Replay env loader s.pc (continuation s) .idle s before first phase mid)
    (suffixRun : Replay env loader s.pc (continuation s) phase mid after later final t)
    (returned : t.pc = continuation s) (a : Address) (byte : BitVec 8) (peer : PeerByte loader s act a) :
    Replay env loader s.pc (continuation s) .idle (patch s a byte) before first phase (patch mid a byte) ∧
      Replay env loader s.pc (continuation s) phase (patch mid a byte) after later final (patch t a byte) := by
  obtain ⟨event, facts, result, bound, canonical⟩ :=
    returnedCanonical entry ready (prefixRun.append suffixRun) returned
  have authorized : ∀ e ∈ before ++ after, Grant loader s act e := by
    intro e seen
    rw [canonical] at seen
    exact expectedTraceGrant entry env.completion e seen
  obtain ⟨stableMid, prefixPatched⟩ := replayPeer entry peer byte (fun _ _ => rfl) prefixRun
    (fun e seen => authorized e (List.mem_append_left _ seen))
  obtain ⟨_, suffixPatched⟩ := replayPeer entry peer byte stableMid suffixRun
    (fun e seen => authorized e (List.mem_append_right _ seen))
  exact ⟨prefixPatched, suffixPatched⟩

theorem childPeers {loader table socket act s start mid finish t phase final
    callerBefore callerAfter childBefore childAfter first later} {env : Environment}
    (entry : Entry loader table socket act s) (ready : env.Ready socket act)
    (prefixRun : Replay env loader s.pc (continuation s) .idle s callerBefore first phase start)
    (childPC : start.pc = childBase s.pc) (childAway : start.pc ≠ continuation s)
    (childPrefix : Segment .macos (childBase s.pc) (childReturn s.pc) start childBefore mid)
    (childSuffix : Segment .macos (childBase s.pc) (childReturn s.pc) mid childAfter finish)
    (childReturned : finish.pc = childReturn s.pc)
    (suffixRun : Replay env loader s.pc (continuation s) phase finish callerAfter later final t)
    (returned : t.pc = continuation s) (a : Address) (byte : BitVec 8) (peer : PeerByte loader s act a) :
    Replay env loader s.pc (continuation s) .idle (patch s a byte) callerBefore first phase (patch start a byte) ∧
      Segment .macos (childBase s.pc) (childReturn s.pc) (patch start a byte) childBefore (patch mid a byte) ∧
      Segment .macos (childBase s.pc) (childReturn s.pc) (patch mid a byte) childAfter (patch finish a byte) ∧
      Replay env loader s.pc (continuation s) phase (patch finish a byte) callerAfter later final (patch t a byte) := by
  have child : Completed .macos (childBase s.pc) (childReturn s.pc) start (childBefore ++ childAfter) finish :=
    (childPrefix.append childSuffix).finish childReturned
  have full := prefixRun.append (.child childPC childAway child suffixRun)
  obtain ⟨event, facts, result, bound, canonical⟩ := returnedCanonical entry ready full returned
  have grants : ∀ e ∈ callerBefore ++ ((childBefore ++ childAfter).map Observation.child ++ callerAfter),
      Grant loader s act e := by
    intro e seen
    rw [canonical] at seen
    exact expectedTraceGrant entry env.completion e seen
  have childGrants : ∀ o ∈ childBefore ++ childAfter, Grant loader s act (.child o) := by
    intro o seen
    exact grants _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, seen, rfl⟩)))
  obtain ⟨stableStart, firstRun⟩ := replayPeer entry peer byte (fun _ _ => rfl) prefixRun
    (fun e seen => grants e (List.mem_append_left _ seen))
  obtain ⟨stableMid, secondRun⟩ := childSegmentPeer entry peer byte stableStart childPrefix
    (fun o seen => childGrants o (List.mem_append_left _ seen))
  obtain ⟨stableFinish, thirdRun⟩ := childSegmentPeer entry peer byte stableMid childSuffix
    (fun o seen => childGrants o (List.mem_append_right _ seen))
  obtain ⟨_, fourthRun⟩ := replayPeer entry peer byte stableFinish suffixRun
    (fun e seen => grants e (List.mem_append_right _ (List.mem_append_right _ seen)))
  exact ⟨firstRun, secondRun, thirdRun, fourthRun⟩

theorem cancelledPeer {loader table socket dest payload s trace timing}
    {env : Environment} (entry : Entry loader table socket (.send dest payload) s)
    (terminal : Terminal loader env socket dest payload s timing trace timing.effects)
    (a : Address) (byte : BitVec 8) (peer : PeerByte loader s (.send dest payload) a) :
    ∃ before atSend, Replay env loader s.pc (continuation s) .idle (patch s a byte) before [] .idle atSend ∧
      atSend.pc = loader.api .sendto ∧ trace = before ++ [.send atSend.pc (arguments atSend)] ∧
      (arguments atSend).Permitted atSend.mem := by
  cases terminal with
  | transfer issued bound =>
    have grants : ∀ e ∈ _, Grant loader s (.send dest payload) e := fun e seen =>
      cancellationTraceGrant (timing := timing) entry (.transfer issued bound) e seen
    obtain ⟨_, path⟩ := replayPeer entry peer byte (fun _ _ => rfl) issued.walk
      (fun e seen => grants e (List.mem_append_left _ seen))
    have atNative := grants _ (List.mem_append_right _ (List.mem_cons_self))
    have payload (i : Nat) (fit : i < (arguments _).payloadLength.toNat) :
        (arguments _).payloadAddress + BitVec.ofNat 64 i ≠ a :=
      fun eq => peer.1 (grantedRead entry atNative (.inl ⟨i, fit, eq.symm⟩))
    have dest (i : Nat) (fit : i < (arguments _).destinationLength.toNat) :
        (arguments _).destinationAddress + BitVec.ofNat 64 i ≠ a :=
      fun eq => peer.1 (grantedRead entry atNative (.inr ⟨i, fit, eq.symm⟩))
    exact ⟨_, _, path, issued.target, rfl, patchPermissions _ a byte _ issued.grants payload dest⟩

end Discv5.ShellSend.ARM64.MacOS
