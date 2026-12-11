import Proofs.Discv5ShellSendARM64WindowsPatch

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)
open Discv5.ShellSockaddr.ARM64 (Segment Completed)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

def textPC (s : State) (a : Address) : Prop := (code s).Contains a ∨ (childCode s).Contains a ∨ ∃ r ∈ imports s.pc, r.Contains a

def StableText (s t : State) : Prop :=
  ∀ a, textPC s a → t.mem.cells a = s.mem.cells a

theorem ordinaryPC (ins : Instr) (s : State) : (Discv5.ShellSockaddr.ARM64.observe ins s).pc = s.pc := by
  unfold Discv5.ShellSockaddr.ARM64.observe
  split <;> rfl

theorem ordinaryAvoidRead {s : State} {a : Address} {code reader : Address → Prop} {event}
    (absent : ¬reader a) (grant : AccessGranted s code reader event) : Away a event.read := by
  intro p n found i within eq
  exact absent (eq ▸ (grant.2.2.1 _ _ found).1 i within)

theorem ordinaryAvoidWrite {sendAPI errorAPI : Address} {s : State} {act : Action} {a : Address} {code reader : Address → Prop} {event}
    (peer : Peer sendAPI errorAPI s act a) (grant : AccessGranted s code reader event) : Away a event.write := by
  intro p n found i within eq
  exact peer.2.2.2.2.2.1 (eq ▸ (grant.2.2.2 _ _ found).1 i within)

theorem textNotWritable {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) {a : Address}
    (inside : textPC s a) : ¬writable s a := by
  rintro (stack | event)
  · obtain ⟨code, child, _⟩ := entry.writesApart (frame s) (by simp)
    rcases inside with h | h | ⟨r, mem, h⟩
    · exact code a h stack
    · exact child a h stack
    · exact entry.importStable r mem _ (by simp) a h stack
  · obtain ⟨code, child, _⟩ := entry.writesApart (eventStorage s) (by simp)
    rcases inside with h | h | ⟨r, mem, h⟩
    · exact code a h event
    · exact child a h event
    · exact entry.importStable r mem _ (by simp) a h event

theorem ordinaryKeepText {sendAPI errorAPI table socket act s u} (e : Entry sendAPI errorAPI table socket act s)
    (native : Program) (ins : Instr) (valid : admits ins = true)
    {code reader : Address → Prop} (grant : AccessGranted s code reader (Discv5.ShellSockaddr.ARM64.observe ins u))
    (stable : StableText s u) : StableText s (native.evalInst ins u) := by
  intro a inside
  refine (ordinaryKeep native u a ins valid ?_).trans (stable a inside)
  intro p n write i fit eq
  exact textNotWritable e inside (eq ▸ (grant.2.2.2 _ _ write).1 i fit)

theorem callerLoaded {sendAPI errorAPI table socket act s t} (entry : Entry sendAPI errorAPI table socket act s)
    (stable : StableText s t) : ImageLoaded s.pc t.mem := by
  intro i
  obtain ⟨aligned, execute, word⟩ := entry.image i
  have same (j : Nat) (fits : j < 4) :
      t.mem.cells (sitePC s.pc i.val + BitVec.ofNat 64 j) =
        s.mem.cells (sitePC s.pc i.val + BitVec.ofNat 64 j) :=
    stable _ (.inl (offset_span entry.codeValid
      (off := 4 * i.val) (width := 4) (by change 4 * i.val + 4 ≤ 172; have := i.isLt; omega) j fits))
  exact ⟨aligned, (allPerm_same _ _ _ same).trans execute, (read32_same _ same).trans word⟩

theorem childLoaded {sendAPI errorAPI table socket act s t} (entry : Entry sendAPI errorAPI table socket act s)
    (stable : StableText s t) : Discv5.ShellSockaddr.ARM64.ImageLoaded .windows (childBase s.pc) t.mem := by
  intro i
  obtain ⟨aligned, execute, word⟩ := entry.childImage i
  have same (j : Nat) (fits : j < 4) :
      t.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) i.val + BitVec.ofNat 64 j) =
        s.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) i.val + BitVec.ofNat 64 j) :=
    stable _ (.inr (.inl (offset_span entry.childCodeValid
      (off := 4 * i.val) (width := 4) (by
        change 4 * i.val + 4 ≤ 148
        have h := i.isLt
        change i.val < 37 at h
        omega) j fits)))
  exact ⟨aligned, (allPerm_same _ _ _ same).trans execute, (read32_same _ same).trans word⟩

private theorem fetchAligned {p : Program} {m : Memory} {pc : Address} {i : Instr}
    (chosen : p.fetchMem m pc = some i) : pc.toNat % 4 = 0 := by
  by_cases aligned : pc.toNat % 4 = 0
  · exact aligned
  · simp [Program.fetchMem, aligned] at chosen

private theorem childInstruction {sendAPI errorAPI table socket act s u} (e : Entry sendAPI errorAPI table socket act s) (stable : StableText s u)
    {ins : Instr} (chosen : (Discv5.ShellSockaddr.ARM64.program .windows (childBase s.pc)).fetchMem u.mem u.pc = some ins)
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
  let site : Fin (Discv5.ShellSockaddr.Profile.windows.words.length) :=
    ⟨n / 4, by change n / 4 < 37; omega⟩
  have found := Discv5.ShellSockaddr.ARM64.fetch_at (childLoaded e stable) site
  change (Discv5.ShellSockaddr.ARM64.program .windows (childBase s.pc)).fetchMem u.mem (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) (n / 4)) = _ at found
  rw [here, chosen] at found
  have known : ∀ i : Fin Discv5.ShellSockaddr.Profile.windows.words.length,
      admits (Discv5.ShellSockaddr.ARM64.instructions .windows)[i.val]! = true := by decide +kernel
  exact Option.some.inj found ▸ known site

theorem childSegmentPeer {sendAPI errorAPI table socket act s u t events a} (e : Entry sendAPI errorAPI table socket act s) (peer : Peer sendAPI errorAPI s act a)
    (byte : BitVec 8) (stable : StableText s u)
    (run : Segment .windows (childBase s.pc) (childReturn s.pc) u events t)
    (authority : ∀ event ∈ events, Granted sendAPI errorAPI s table socket act (.child event)) :
    StableText s t ∧ Segment .windows (childBase s.pc) (childReturn s.pc)
      (patch u a byte) events (patch t a byte) := by
  induction run with
  | nil => exact ⟨stable, .nil _⟩
  | @next u t events ins live inside fetched rest ih =>
    have grant : AccessGranted s (childCode s).Contains (readable s act) (Discv5.ShellSockaddr.ARM64.observe ins u) :=
      authority _ List.mem_cons_self
    have contains : (childCode s).Contains u.pc := by
      have h := grant.1 0 (by decide)
      rw [ordinaryPC, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      exact h
    have instruction := childInstruction e stable fetched contains
    let native := Discv5.ShellSockaddr.ARM64.program .windows (childBase s.pc)
    have nextStable := ordinaryKeepText e native ins instruction grant stable
    have update := scalarPatch native u a byte ins instruction (ordinaryAvoidRead peer.2.2.2.2.1 grant) (ordinaryAvoidWrite peer grant)
    have fetched' : (Discv5.ShellSockaddr.ARM64.program .windows (childBase s.pc)).fetchMem
        (patch u a byte).mem (patch u a byte).pc = some ins := by
      refine (fetchPatch _ u a byte ?_).trans fetched
      intro i hi eq
      exact peer.2.1 (by have h := grant.1 i hi; rw [ordinaryPC, eq] at h; exact h)
    obtain ⟨stableEnd, rest'⟩ := ih nextStable (fun x h => authority x (List.mem_cons_of_mem _ h))
    refine ⟨stableEnd, ?_⟩
    rw [← ordinaryObservationPatch ins u a byte]
    exact .next live inside fetched' (update ▸ rest')

theorem childToSegment {base stop s t events}
    (run : Completed .windows base stop s events t) : Segment .windows base stop s events t := by
  induction run with
  | returned => exact .nil _
  | next live inside fetch _ ih => exact .next live inside fetch ih


private theorem completedAtReturn {base stop s t events} (run : Completed .windows base stop s events t) : t.pc = stop := by
  induction run with
  | returned pc => exact pc
  | next _ _ _ _ ih => exact ih

private theorem callerInstr {sendAPI errorAPI table socket act s u}
    (e : Entry sendAPI errorAPI table socket act s) (stable : StableText s u)
    (site : Site) (pos : u.pc = sitePC s.pc site.val)
    {ins : Instr} (fetched : (program s.pc).fetchMem u.mem u.pc = some ins) :
    admits ins = true := by
  have model := fetch_at (callerLoaded e stable) site
  rw [← pos, fetched] at model
  have studied : ∀ k : Site, admits instructions[k.val]! = true := by decide +kernel
  exact (Option.some.inj model).symm ▸ studied site

private theorem thunkExtent {sendAPI errorAPI table socket act s}
    (e : Entry sendAPI errorAPI table socket act s) (name : Import) (i : Fin 3) :
    Span (Region.mk (thunkPC s.pc name) 12).Contains (sitePC (thunkPC s.pc name) i.val) 4 := by
  have member : Region.mk (thunkPC s.pc name) 12 ∈ imports s.pc := by cases name <;> simp [imports, thunkPC]
  exact offset_span (e.importValid _ member) (off := 4 * i.val) (width := 4)
    (by change 4 * i.val + 4 ≤ 12; have := i.isLt; omega)

private theorem thunkInstr {sendAPI errorAPI table socket act s u}
    (e : Entry sendAPI errorAPI table socket act s) (stable : StableText s u)
    (name : Import) (i : Fin 3) (pos : u.pc = sitePC (thunkPC s.pc name) i.val)
    {ins : Instr} (fetched : (thunkProgram s.pc name).fetchMem u.mem u.pc = some ins) :
    admits ins = true := by
  have initial : ∀ k : Fin 3, let pc := sitePC (thunkPC s.pc name) k.val
      pc.toNat % 4 = 0 ∧ s.mem.canExec pc 4 = true ∧ s.mem.read32 pc = (thunkWords name)[k.val]! := by
    cases name
    · exact e.sendLoaded.1
    · exact e.errorLoaded.1
  obtain ⟨aligned, exec, word⟩ := initial i
  have bytes : ∀ j < 4, u.mem.cells (sitePC (thunkPC s.pc name) i.val + BitVec.ofNat 64 j) =
      s.mem.cells (sitePC (thunkPC s.pc name) i.val + BitVec.ofNat 64 j) := by
    intro j hj
    exact stable _ (.inr (.inr ⟨_, by cases name <;> simp [imports, thunkPC], thunkExtent e name i j hj⟩))
  have execute : u.mem.canExec (sitePC (thunkPC s.pc name) i.val) 4 = true := (allPerm_same (m := s.mem) (n := u.mem) (·.x) _ _ bytes).trans exec
  have decoded := (read32_same _ bytes).trans word
  have model : (thunkProgram s.pc name).fetchMem u.mem u.pc =
      some (importInstructions (iatOffset name))[i.val]! := by
    rw [pos]
    have absent : (thunkProgram s.pc name).externAt? (sitePC (thunkPC s.pc name) i.val) = none := rfl
    simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
      aligned, ne_self_iff_false, execute, Bool.not_true, decoded, thunk_decode name i]
  have known : ∀ (n : Import) (j : Fin 3), admits (importInstructions (iatOffset n))[j.val]! = true := by
    intro n
    cases n <;> decide +kernel
  exact Option.some.inj (model.symm.trans fetched) ▸ known name i

private theorem ordinaryPeerRead {sendAPI errorAPI s act a}
    (peer : Peer sendAPI errorAPI s act a) :
    ¬ (readable s act a ∨ (Region.mk (sendSlot s.pc) 8).Contains a ∨ (Region.mk (errorSlot s.pc) 8).Contains a) := by
  rintro (read | send | error)
  · exact peer.2.2.2.2.1 read
  · exact peer.2.2.1 _ (by simp [imports]) send
  · exact peer.2.2.1 _ (by simp [imports]) error

theorem Replay.peer {sendAPI errorAPI table socket act s u t env phase final events sent a}
    (e : Entry sendAPI errorAPI table socket act s) (allowed : Peer sendAPI errorAPI s act a) (byte : BitVec 8)
    (stable : StableText s u)
    (run : Replay env s.pc (continuation s) sendAPI errorAPI phase u events sent final t)
    (authority : ∀ event ∈ events, Granted sendAPI errorAPI s table socket act event) :
    StableText s t ∧ Replay env s.pc (continuation s) sendAPI errorAPI phase
      (patch u a byte) events sent final (patch t a byte) := by
  induction run with
  | done => exact ⟨stable, .done _ _⟩
  | @step phase final u t tail sent ins site running inside pos fetch rest ih =>
    have kind := callerInstr e stable site pos fetch
    have codeApart : ∀ i < 4, u.pc + BitVec.ofNat 64 i ≠ a := by
      intro i hi eq
      apply allowed.1
      rw [← eq, pos]
      exact offset_span e.codeValid (off := 4 * site.val) (width := 4)
        (by change 4 * site.val + 4 ≤ 172; have := site.isLt; omega) i hi
    have fetched := (fetchPatch _ u a byte codeApart).trans fetch
    have grant := authority _ List.mem_cons_self
    have same := ordinaryKeepText e (program s.pc) ins kind grant stable
    have update := scalarPatch (program s.pc) u a byte ins kind
      (ordinaryAvoidRead (ordinaryPeerRead allowed) grant) (ordinaryAvoidWrite allowed grant)
    obtain ⟨last, tailPatched⟩ := ih same (fun x h => authority x (List.mem_cons_of_mem _ h))
    refine ⟨last, ?_⟩
    rw [← ordinaryObservationPatch ins u a byte]
    exact .step site running inside pos fetched (update ▸ tailPatched)
  | @thunk phase final u t tail sent ins name site running inside pos fetch rest ih =>
    have kind := thunkInstr e stable name site pos fetch
    have codeApart : ∀ i < 4, u.pc + BitVec.ofNat 64 i ≠ a := by
      intro i hi eq
      apply allowed.2.2.1 (Region.mk (thunkPC s.pc name) 12) (by cases name <;> simp [imports, thunkPC])
      rw [← eq, pos]
      exact thunkExtent e name site i hi
    have fetched := (fetchPatch _ u a byte codeApart).trans fetch
    have grant := authority _ List.mem_cons_self
    have same := ordinaryKeepText e (thunkProgram s.pc name) ins kind grant stable
    have update := scalarPatch (thunkProgram s.pc name) u a byte ins kind
      (ordinaryAvoidRead (ordinaryPeerRead allowed) grant) (ordinaryAvoidWrite allowed grant)
    obtain ⟨last, tailPatched⟩ := ih same (fun x h => authority x (List.mem_cons_of_mem _ h))
    refine ⟨last, ?_⟩
    rw [← ordinaryObservationPatch ins u a byte]
    exact .thunk name site running inside pos fetched (update ▸ tailPatched)
  | @child phase final u mid t localEvents tail sent pos inside child rest ih =>
    have childGrants (event : Discv5.ShellSockaddr.ARM64.Observation) (member : event ∈ localEvents) :
        Granted sendAPI errorAPI s table socket act (.child event) :=
      authority _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨event, member, rfl⟩)))
    obtain ⟨midStable, childPatched⟩ := childSegmentPeer e allowed byte stable (childToSegment child) childGrants
    obtain ⟨last, tailPatched⟩ := ih midStable (fun x member => authority x (List.mem_append.mpr (.inr member)))
    exact ⟨last, .child pos inside (childPatched.finish (completedAtReturn (t := mid) child)) tailPatched⟩
  | @send u t tail sent final live away pc lr permitted rest ih =>
    have access : SendGranted s table socket act (arguments u) := (authority _ List.mem_cons_self).2.2
    obtain ⟨_, _, _, _, _, _, payload, _, dest, _⟩ := access
    have readPayload (i : Nat) (hi : i < (arguments u).payloadLength.toNat) :
        (arguments u).payloadAddress + BitVec.ofNat 64 i ≠ a := by
      intro eq
      exact allowed.2.2.2.2.1 (.inr (.inr (eq ▸ payload i hi)))
    have readDestination (i : Nat) (hi : i < (arguments u).destinationLength.toNat) :
        (arguments u).destinationAddress + BitVec.ofNat 64 i ≠ a := by
      intro eq
      exact allowed.2.2.2.2.1 (.inl (eq ▸ dest i hi))
    have permitted' : (arguments (patch u a byte)).Permitted (patch u a byte).mem := by
      obtain ⟨flags, pay, addr⟩ := permitted
      refine ⟨flags, ?_, ?_⟩
      · exact Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ pay
      · exact Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ addr
    obtain ⟨last, tailPatched⟩ := ih stable (fun x h => authority x (List.mem_cons_of_mem _ h))
    refine ⟨last, ?_⟩
    rw [← transferredPatch env.completion u a byte readPayload readDestination]
    exact .send live away pc lr permitted' tailPatched
  | getError live away pc lr rest ih =>
    obtain ⟨last, tailPatched⟩ := ih stable (fun x h => authority x (List.mem_cons_of_mem _ h))
    exact ⟨last, .getError live away pc lr tailPatched⟩

end Discv5.ShellSend.ARM64.Windows
