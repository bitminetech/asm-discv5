import Proofs.Discv5ShellSendARM64LinuxPatch

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)
open Discv5.ShellSockaddr.ARM64 (Segment Completed)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

def textPC (s : State) (a : Address) : Prop := (code s).Contains a ∨ (childCode s).Contains a

def StableText (s t : State) : Prop :=
  ∀ a, textPC s a → t.mem.cells a = s.mem.cells a

theorem ordinaryPC (ins : Instr) (s : State) : (Discv5.ShellSockaddr.ARM64.observe ins s).pc = s.pc := by
  unfold Discv5.ShellSockaddr.ARM64.observe
  split <;> rfl

theorem ordinaryAvoidRead {s : State} {act : Action} {a : Address} {region : Region} {event}
    (peer : Peer s act a) (grant : AccessGranted s act region event) : Away a event.read := by
  intro p n found i within eq
  exact peer.2.2.1 (eq ▸ (grant.2.2.1 _ _ found).1 i within)

theorem ordinaryAvoidWrite {s : State} {act : Action} {a : Address} {region : Region} {event}
    (peer : Peer s act a) (grant : AccessGranted s act region event) : Away a event.write := by
  intro p n found i within eq
  exact peer.2.2.2.1 (eq ▸ (grant.2.2.2 _ _ found).1 i within)

theorem textNotWritable {table socket act s} (entry : Entry table socket act s) {a : Address}
    (inside : textPC s a) : ¬writable s a := by
  rintro (stack | event)
  · obtain ⟨code, child, _⟩ := entry.writesApart (frame s) (by simp)
    exact inside.elim (fun h => code a h stack) (fun h => child a h stack)
  · obtain ⟨code, child, _⟩ := entry.writesApart (eventStorage s) (by simp)
    exact inside.elim (fun h => code a h event) (fun h => child a h event)

theorem ordinaryKeepText {table socket act s u} (e : Entry table socket act s)
    (native : Program) (ins : Instr) (valid : admits ins = true)
    {region : Region} (grant : AccessGranted s act region (Discv5.ShellSockaddr.ARM64.observe ins u))
    (stable : StableText s u) : StableText s (native.evalInst ins u) := by
  intro a inside
  refine (ordinaryKeep native u a ins valid ?_).trans (stable a inside)
  intro p n write i fit eq
  exact textNotWritable e inside (eq ▸ (grant.2.2.2 _ _ write).1 i fit)

theorem callerLoaded {table socket act s t} (entry : Entry table socket act s)
    (stable : StableText s t) : ImageLoaded s.pc t.mem := by
  intro i
  obtain ⟨aligned, execute, word⟩ := entry.image i
  have same (j : Nat) (fits : j < 4) :
      t.mem.cells (sitePC s.pc i.val + BitVec.ofNat 64 j) =
        s.mem.cells (sitePC s.pc i.val + BitVec.ofNat 64 j) :=
    stable _ (.inl (offset_span entry.codeValid
      (off := 4 * i.val) (width := 4) (by change 4 * i.val + 4 ≤ 168; have := i.isLt; omega) j fits))
  exact ⟨aligned, (allPerm_same _ _ _ same).trans execute, (read32_same _ same).trans word⟩

theorem childLoaded {table socket act s t} (entry : Entry table socket act s)
    (stable : StableText s t) : Discv5.ShellSockaddr.ARM64.ImageLoaded .linux (childBase s.pc) t.mem := by
  intro i
  obtain ⟨aligned, execute, word⟩ := entry.childImage i
  have same (j : Nat) (fits : j < 4) :
      t.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) i.val + BitVec.ofNat 64 j) =
        s.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) i.val + BitVec.ofNat 64 j) :=
    stable _ (.inr (offset_span entry.childCodeValid
      (off := 4 * i.val) (width := 4) (by
        change 4 * i.val + 4 ≤ 148
        have h := i.isLt
        change i.val < 37 at h
        omega) j fits))
  exact ⟨aligned, (allPerm_same _ _ _ same).trans execute, (read32_same _ same).trans word⟩

private theorem fetchAligned {p : Program} {m : Memory} {pc : Address} {i : Instr}
    (chosen : p.fetchMem m pc = some i) : pc.toNat % 4 = 0 := by
  by_cases aligned : pc.toNat % 4 = 0
  · exact aligned
  · simp [Program.fetchMem, aligned] at chosen

private theorem childInstruction {table socket act s u} (e : Entry table socket act s) (stable : StableText s u)
    {ins : Instr} (chosen : (Discv5.ShellSockaddr.ARM64.program .linux (childBase s.pc)).fetchMem u.mem u.pc = some ins)
    (inside : (childCode s).Contains u.pc) : admits ins = true := by
  have aligned := fetchAligned chosen
  have childAligned := (e.childImage ⟨0, by decide⟩).1
  change (childBase s.pc + 0#64).toNat % 4 = 0 at childAligned
  rw [BitVec.add_zero] at childAligned
  let n := u.pc.toNat - (childBase s.pc).toNat
  have left := inside.1
  have right := inside.2
  change (childBase s.pc).toNat ≤ u.pc.toNat at left
  change u.pc.toNat < (childBase s.pc).toNat + 148 at right
  have nlt : n < 148 := by dsimp [n]; omega
  have multiple : 4 * (n / 4) = n := by dsimp [n]; omega
  have here : Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) (n / 4) = u.pc := by
    unfold Discv5.ShellSockaddr.ARM64.sitePC
    rw [multiple]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    have sum : (childBase s.pc).toNat + n = u.pc.toNat := by dsimp [n]; omega
    rw [sum, Nat.mod_eq_of_lt u.pc.isLt]
  let site : Fin (Discv5.ShellSockaddr.Profile.linux.words.length) :=
    ⟨n / 4, by change n / 4 < 37; omega⟩
  have found := Discv5.ShellSockaddr.ARM64.fetch_at (childLoaded e stable) site
  change (Discv5.ShellSockaddr.ARM64.program .linux (childBase s.pc)).fetchMem u.mem (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) (n / 4)) = _ at found
  rw [here, chosen] at found
  have known : ∀ i : Fin Discv5.ShellSockaddr.Profile.linux.words.length,
      admits (Discv5.ShellSockaddr.ARM64.instructions .linux)[i.val]! = true := by decide +kernel
  exact Option.some.inj found ▸ known site

theorem childSegmentPeer {table socket act s u t events a} (e : Entry table socket act s) (peer : Peer s act a)
    (byte : BitVec 8) (stable : StableText s u)
    (run : Segment .linux (childBase s.pc) (childReturn s.pc) u events t)
    (authority : ∀ event ∈ events, Granted s table socket act (.child event)) :
    StableText s t ∧ Segment .linux (childBase s.pc) (childReturn s.pc)
      (patch u a byte) events (patch t a byte) := by
  induction run with
  | nil => exact ⟨stable, .nil _⟩
  | @next u t events ins live inside fetched rest ih =>
    have grant : AccessGranted s act (childCode s) (Discv5.ShellSockaddr.ARM64.observe ins u) :=
      authority _ List.mem_cons_self
    have contains : (childCode s).Contains u.pc := by
      have h := grant.1 0 (by decide)
      rw [ordinaryPC, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      exact h
    have instruction := childInstruction e stable fetched contains
    let native := Discv5.ShellSockaddr.ARM64.program .linux (childBase s.pc)
    have nextStable := ordinaryKeepText e native ins instruction grant stable
    have update := scalarPatch native u a byte ins instruction (ordinaryAvoidRead peer grant) (ordinaryAvoidWrite peer grant)
    have fetched' : (Discv5.ShellSockaddr.ARM64.program .linux (childBase s.pc)).fetchMem
        (patch u a byte).mem (patch u a byte).pc = some ins := by
      refine (fetchPatch _ u a byte ?_).trans fetched
      intro i hi eq
      exact peer.2.1 (by have h := grant.1 i hi; rw [ordinaryPC, eq] at h; exact h)
    obtain ⟨stableEnd, rest'⟩ := ih nextStable (fun x h => authority x (List.mem_cons_of_mem _ h))
    refine ⟨stableEnd, ?_⟩
    rw [← ordinaryObservationPatch ins u a byte]
    exact .next live inside fetched' (update ▸ rest')

theorem childToSegment {base stop s t events}
    (run : Completed .linux base stop s events t) : Segment .linux base stop s events t := by
  induction run with
  | returned => exact .nil _
  | next live inside fetch _ ih => exact .next live inside fetch ih


private theorem completedAtReturn {base stop s t events} (run : Completed .linux base stop s events t) : t.pc = stop := by
  induction run with
  | returned pc => exact pc
  | next _ _ _ _ ih => exact ih

private theorem callerInstr {table socket act s u c} (e : Entry table socket act s) (stable : StableText s u)
    (site : Site) (pos : u.pc = sitePC s.pc site.val)
    {ins : Instr} (fetched : (program s.pc c).fetchMem u.mem u.pc = some ins) :
    admits ins = true ∨ ins = .system false 0 := by
  have model := fetch_at c (callerLoaded e stable) site
  rw [← pos, fetched] at model
  have studied : ∀ k : Site, admits instructions[k.val]! = true ∨ instructions[k.val]! = .system false 0 := by
    decide +kernel
  exact (Option.some.inj model).symm ▸ studied site

theorem callerObservePatch (ins : Instr) (s : State) (a : Address) (byte : BitVec 8) :
    observe (patch s a byte) ins = observe s ins := by
  unfold observe
  split
  · rfl
  · rw [ordinaryObservationPatch]

private theorem observedScalar (i : Instr) (u : State) (ok : admits i = true) :
    observe u i = .ordinary (Discv5.ShellSockaddr.ARM64.observe i u) := by
  unfold observe
  split
  · contradiction
  · rfl

private theorem effectsScalar (i : Instr) (u : State) (c : Completion) (ok : admits i = true) :
    effects c u i = [] := by
  unfold effects
  split
  · contradiction
  · rfl

theorem Replay.peer {table socket act s u t c events sent a}
    (e : Entry table socket act s) (allowed : Peer s act a) (byte : BitVec 8)
    (stable : StableText s u) (run : Replay c s.pc (continuation s) u events sent t)
    (authority : ∀ event ∈ events, Granted s table socket act event) :
    StableText s t ∧ Replay c s.pc (continuation s) (patch u a byte) events sent (patch t a byte) := by
  induction run with
  | done => exact ⟨stable, .done _⟩
  | @step u t tail sent ins site running inside pos fetch rest ih =>
    have kind := callerInstr e stable site pos fetch
    have codeApart : ∀ i < 4, u.pc + BitVec.ofNat 64 i ≠ a := by
      intro i hi eq
      apply allowed.1
      rw [← eq, pos]
      exact offset_span e.codeValid (off := 4 * site.val) (width := 4)
        (by change 4 * site.val + 4 ≤ 168; have := site.isLt; omega) i hi
    have fetched := (fetchPatch _ u a byte codeApart).trans fetch
    have grant := authority _ List.mem_cons_self
    have remains := fun x h => authority x (List.mem_cons_of_mem _ h)
    rcases kind with normal | rfl
    · have access : AccessGranted s act (code s) (Discv5.ShellSockaddr.ARM64.observe ins u) := by
        rw [observedScalar _ _ normal] at grant
        exact grant
      have same := ordinaryKeepText e (program s.pc c) ins normal access stable
      have step := scalarPatch (program s.pc c) u a byte ins normal (ordinaryAvoidRead allowed access)
        (ordinaryAvoidWrite allowed access)
      obtain ⟨last, tailPatched⟩ := ih same remains
      refine ⟨last, ?_⟩
      rw [← callerObservePatch ins u a byte, effectsScalar ins u c normal,
        ← effectsScalar ins (patch u a byte) c normal]
      exact .step site running inside pos fetched (step ▸ tailPatched)
    · have access : SendGranted s table socket act u.pc (arguments u) := grant
      have readPayload (i : Nat) (hi : i < (arguments u).payloadLength.toNat) :
          (arguments u).payloadAddress + BitVec.ofNat 64 i ≠ a := by
        intro eq
        exact allowed.2.2.1 (.inr (.inr (eq ▸ access.2.2.2.2.2.2.2.2.2.1 i hi)))
      have readDestination (i : Nat) (hi : i < (arguments u).destinationLength.toNat) :
          (arguments u).destinationAddress + BitVec.ofNat 64 i ≠ a := by
        intro eq
        exact allowed.2.2.1 (.inl (eq ▸ access.2.2.2.2.2.2.2.2.2.2.2.1 i hi))
      have same : StableText s ((program s.pc c).evalInst (.system false 0) u) :=
        fun addr h => (congrArg (fun m : Memory => m.cells addr) (sendKeep s.pc c u)).trans (stable addr h)
      have step := svcPatch s.pc c u a byte readPayload readDestination
      obtain ⟨last, tailPatched⟩ := ih same remains
      refine ⟨last, ?_⟩
      have sends : effects c (patch u a byte) (.system false 0) = effects c u (.system false 0) :=
        congrArg List.singleton (transferredPatch c u a byte readPayload readDestination)
      rw [← callerObservePatch (.system false 0) u a byte, ← sends]
      exact .step site running inside pos fetched (step ▸ tailPatched)
  | @child u mid t localEvents tail sent pos inside child rest ih =>
    have childGrants (event : Discv5.ShellSockaddr.ARM64.Observation) (member : event ∈ localEvents) :
        Granted s table socket act (.child event) :=
      authority _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨event, member, rfl⟩)))
    obtain ⟨midStable, childPatched⟩ := childSegmentPeer e allowed byte stable (childToSegment child) childGrants
    obtain ⟨last, tailPatched⟩ := ih midStable (fun x member => authority x (List.mem_append.mpr (.inr member)))
    exact ⟨last, .child pos inside (childPatched.finish (completedAtReturn (t := mid) child)) tailPatched⟩

end Discv5.ShellSend.ARM64.Linux
