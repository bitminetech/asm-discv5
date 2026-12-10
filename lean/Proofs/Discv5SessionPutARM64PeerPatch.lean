import Proofs.Discv5SessionPutARM64Concurrency
import Proofs.Discv5SessionPutARM64PeerSupport
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false
open Discv5.SetEndpoint.ARM64 (patch PeerSeparate supportedInstruction)

/-- A fetched replay whose actual instructions admit the checked peer-byte rule. -/
inductive PatchClassified (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : PatchClassified base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i →
      (i ∈ instructions ∨ findLinkedInstruction i ∨ i ∈ Discv5.Copy.ARM64.instructions) →
      supportedInstruction i = true →
      (∀ state, observe state i = Discv5.EntrySet.ARM64.observe state i) →
      PatchClassified base stop ((program base).evalInst i s) trace t →
      PatchClassified base stop s (observe s i :: trace) t

theorem PatchClassified.patch {base stop peer : Address} {s t : State}
    {events : List Access} (byte : BitVec 8)
    (run : PatchClassified base stop s events t)
    (separate : ∀ event ∈ events, PeerSeparate peer event) :
    Replay base stop (patch s peer byte) events (patch t peer byte) := by
  induction run with
  | done => exact .done _
  | @next current final i tail live away fetch member supported agree rest ih =>
    have apart : PeerSeparate peer (Discv5.EntrySet.ARM64.observe current i) := by
      rw [← agree]
      exact separate _ (by simp)
    have fetchApart : ∀ j < 4, current.pc + BitVec.ofNat 64 j ≠ peer := by
      have h := apart.1
      simp only [Discv5.EntrySet.ARM64.observe] at h
      repeat' split at h <;> simp_all [Discv5.Bucket.ARM64.observe]
      all_goals repeat' split at h <;> simp_all
    have patchedFetch := (Discv5.SessionPut.PeerSupport.patch_fetch base current peer byte fetchApart).trans fetch
    have next := ih (fun event member => separate event (by simp [member]))
    have commutes := Discv5.SessionPut.PeerSupport.supported_patch base current peer byte i supported apart
    change (program base).evalInst i (Discv5.SetEndpoint.ARM64.patch current peer byte) = Discv5.SetEndpoint.ARM64.patch ((program base).evalInst i current) peer byte at commutes
    rw [← commutes] at next
    have head := Replay.next (s := Discv5.SetEndpoint.ARM64.patch current peer byte) (by simpa [patch] using live)
      (by simpa [patch] using away) (by simpa [program, Discv5.SetEndpoint.ARM64.program, Program.fetchMem, Program.externAt?, Program.ofWords] using patchedFetch) next
    simpa only [agree, Discv5.SessionPut.PeerSupport.patch_observe] using head
def patchObserved : Instr → Bool
  | .ldr .W32 .B8 false _ _ => true
  | .ldr .W64 .X64 false _ _ => true
  | .ldr .. => false
  | _ => true

theorem patch_observer_agrees (i : Instr) (ok : patchObserved i = true) (s : State) :
    observe s i = Discv5.EntrySet.ARM64.observe s i := by
  cases i <;> simp_all [patchObserved, observe, Discv5.SessionFind.ARM64.observe,
    Discv5.EntrySet.ARM64.observe, Discv5.Bucket.ARM64.observe]
  case ldr width size signed reg mode =>
    cases width <;> cases size <;> cases signed <;>
      simp_all [patchObserved, observe, Discv5.SessionFind.ARM64.observe,
        Discv5.EntrySet.ARM64.observe, Discv5.Bucket.ARM64.observe, MemWidth.bytes]

theorem linked_patch_forms (i : Instr)
    (member : i ∈ instructions ∨ findLinkedInstruction i ∨ i ∈ Discv5.Copy.ARM64.instructions) :
    supportedInstruction i = true ∧ patchObserved i = true := by
  have a : instructions.all (fun i => supportedInstruction i && patchObserved i) = true := by decide +kernel
  have b : Discv5.SessionFind.ARM64.instructions.all (fun i => supportedInstruction i && patchObserved i) = true := by decide +kernel
  have c : Discv5.Model.ByteEqual.ARM64.instructions.all (fun i => supportedInstruction i && patchObserved i) = true := by decide +kernel
  have d : Discv5.Copy.ARM64.instructions.all (fun i => supportedInstruction i && patchObserved i) = true := by decide +kernel
  rcases member with h | h | h
  · simpa only [Bool.and_eq_true] using List.all_eq_true.mp a i h
  · rcases h with h | h
    · simpa only [Bool.and_eq_true] using List.all_eq_true.mp b i h
    · simpa only [Bool.and_eq_true] using List.all_eq_true.mp c i h
  · simpa only [Bool.and_eq_true] using List.all_eq_true.mp d i h

/-- Convert an instruction-image invariant on actual prefixes into a classified replay. -/
theorem replay_classified_from_images {base stop : Address} {initial start final : State}
    {before events : List Access}
    (invariant : ∀ q prior i, Replay base stop initial prior q → q.pc ≠ stop →
      (program base).fetchMem q.mem q.pc = some i →
      i ∈ instructions ∨ findLinkedInstruction i ∨ i ∈ Discv5.Copy.ARM64.instructions)
    (priorRun : Replay base stop initial before start)
    (run : Replay base stop start events final) : PatchClassified base stop start events final := by
  induction run generalizing before with
  | done => exact .done _
  | @next current final i tail live away fetch rest ih =>
    have member := invariant current before i priorRun away fetch
    have forms := linked_patch_forms i member
    have first : Replay base stop current [observe current i] ((program base).evalInst i current) :=
      .next live away fetch (.done _)
    exact .next live away fetch member forms.1 (patch_observer_agrees i forms.2) (ih (priorRun.append first))

theorem PatchClassified.suffix {base stop : Address} {s u t : State}
    {events prior : List Access}
    (whole : PatchClassified base stop s events t) (atStop : t.pc = stop)
    (segment : Replay base stop s prior u) :
    PatchClassified base stop u (events.drop prior.length) t := by
  induction whole generalizing prior u with
  | done =>
    cases segment with
    | done => exact .done _
    | next live away => exact (away atStop).elim
  | @next current final i trace live away fetch member supported agree rest ih =>
    cases segment with
    | done => exact .next live away fetch member supported agree rest
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      simpa using ih atStop more

/-- A peer byte outside the entire actual trace can be patched after any prefix. -/
theorem classified_peer_patch_at_prefix {base stop peer : Address} {s u t : State}
    {events prior : List Access} (byte : BitVec 8)
    (whole : PatchClassified base stop s events t) (atStop : t.pc = stop)
    (segment : Replay base stop s prior u)
    (separate : ∀ event ∈ events, PeerSeparate peer event) :
    Replay base stop (patch u peer byte) (events.drop prior.length) (patch t peer byte) := by
  apply (whole.suffix atStop segment).patch byte
  intro event member
  exact separate event (List.mem_of_mem_drop member)

theorem entry_loans_peer_separate {base stop peer : Address} {a b za zb : State} {trace : List Access}
    (pc : a.pc = sitePC base (0 : Site)) (loans : EntryEventLoans base stop a b trace za zb)
    (outside : ¬EntryProtected base a peer) : ∀ e ∈ trace, PeerSeparate peer e := by
  intro e he
  obtain ⟨code,data⟩ := entry_trace_protected pc loans e he
  refine ⟨?_,?_,?_⟩
  · intro j hj equal; exact outside (equal ▸ code j hj)
  · intro p w read j hj equal; exact outside (equal ▸ data p w (Or.inl read) j hj)
  · intro p w write j hj equal; exact outside (equal ▸ data p w (Or.inr write) j hj)

theorem entry_classified_peer_at_prefix {base stop peer : Address} {a b u za zb : State}
    {trace prior : List Access} (byte : BitVec 8)
    (pc : a.pc = sitePC base (0 : Site)) (loans : EntryEventLoans base stop a b trace za zb)
    (whole : PatchClassified base stop a trace za) (atStop : za.pc = stop)
    (segment : Replay base stop a prior u) (outside : ¬EntryProtected base a peer) :
    Replay base stop (patch u peer byte) (trace.drop prior.length) (patch za peer byte) :=
  classified_peer_patch_at_prefix byte whole atStop segment (entry_loans_peer_separate pc loans outside)

/-- Lift the already checked lookup and its nested byte comparisons into the
    instruction classifier used by the peer-byte commutation theorem. -/
theorem find_classified_patch {base stop fb fs : Address} {s t : State} {trace : List Access}
    (run : FindClassified fb fs s trace t) (outside : ∀ e ∈ trace, e.pc ≠ stop) :
    PatchClassified base stop s trace t := by
  induction run with
  | done => exact .done _
  | @next current final i tail live away fetch member rest ih =>
    have ne : current.pc ≠ stop := by
      have h := outside (Discv5.SessionFind.ARM64.observe current i) (by simp)
      simpa only [find_observe_pc] using h
    have tailOutside : ∀ e ∈ tail, e.pc ≠ stop := by
      intro e he; exact outside e (by simp [he])
    have fetched : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program, Discv5.SessionFind.ARM64.program, Program.fetchMem, Program.externAt?, Program.ofWords] using fetch
    have eval : (program base).evalInst i current = (Discv5.SessionFind.ARM64.program fb).evalInst i current := by rfl
    have forms := linked_patch_forms i (Or.inr (Or.inl member))
    have obs := find_observation_agrees current i member
    simpa only [← obs,eval] using PatchClassified.next live ne fetched (Or.inr (Or.inl member)) forms.1
      (patch_observer_agrees i forms.2) (by simpa only [← eval] using ih tailOutside)

/-- The checked copy replay carries its fetched instruction in each child event. -/
theorem copy_classified_patch {base stop cb cs : Address} {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay cb cs s trace t)
    (outside : ∀ e ∈ trace, e.pc ≠ stop)
    (allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions) :
    PatchClassified base stop s (trace.map copyAccess) t := by
  induction run with
  | done => exact .done _
  | @next s t i trace running inside fetched rest ih =>
    have ne : s.pc ≠ stop := by
      have h := outside (Discv5.Copy.ARM64.observe s i) (by simp)
      simpa only [copy_observe_pc] using h
    have tail : ∀ e ∈ trace, e.pc ≠ stop := by
      intro e he; exact outside e (by simp [he])
    have tailAllowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
      intro e he; exact allowed e (by simp [he])
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Copy.ARM64.program, Program.fetchMem, Program.externAt?, Program.ofWords] using fetched
    have inst := allowed (Discv5.Copy.ARM64.observe s i) (by simp)
    have instEq : (Discv5.Copy.ARM64.observe s i).instruction = i := by
      unfold Discv5.Copy.ARM64.observe
      repeat split <;> rfl
    rw [instEq] at inst
    have eval : (program base).evalInst i s = (Discv5.Copy.ARM64.program cb).evalInst i s := by
      simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inst
      rcases inst with h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> rfl
    have obs := copy_observation_access s i inst
    have forms := linked_patch_forms i (Or.inr (Or.inr inst))
    simpa only [List.map_cons,← obs,eval] using PatchClassified.next running ne fetch
      (Or.inr (Or.inr inst)) forms.1 (patch_observer_agrees i forms.2) (by simpa only [← eval] using ih tail tailAllowed)

theorem PatchClassified.append {base stop : Address} {s u t : State} {left right : List Access}
    (head : PatchClassified base stop s left u) (tail : PatchClassified base stop u right t) :
    PatchClassified base stop s (left ++ right) t := by
  induction head with
  | done => exact tail
  | next live away fetch member forms agree rest ih => exact .next live away fetch member forms agree (ih tail)

theorem parent_single_classified {base stop : Address} {s t : State} {event : Access}
    (run : Replay base stop s [event] t) (site : Site)
    (loaded : ImageLoaded base s.mem) (pc : s.pc = sitePC base site) :
    PatchClassified base stop s [event] t := by
  cases run with
  | @next current final i tail live away fetched rest =>
    cases rest with
    | done =>
      have canonical := fetch_image loaded site
      rw [pc] at fetched
      have eq := Option.some.inj (fetched.symm.trans canonical)
      subst i
      have bound : site.val < instructions.length := by
        change site.val < 60
        exact site.isLt
      have member : instructions[site.val]! ∈ instructions := by
        rw [getElem!_pos instructions site.val bound]
        exact List.getElem_mem bound
      have forms := linked_patch_forms _ (Or.inl member)
      exact .next live away (pc ▸ fetched) (Or.inl member) forms.1 (patch_observer_agrees _ forms.2) (.done _)

theorem prologue_saves_classified (n : Nat) {base stop : Address} {s : State} (bound : n ≤ 5)
    (running : s.status = .Running) (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, 2 ≤ i.val → i.val ≤ 6 → sitePC base i ≠ stop)
    (loans : ∀ k, 0 < k → k < 6 → ImageLoaded base (Discv5.Bucket.ARM64.pushed s k).mem ∧
      (Discv5.Bucket.ARM64.pushed s k).spAligned = true ∧
      (Discv5.Bucket.ARM64.pushed s k).mem.canWrite ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (16*k)) 8 = true ∧
      (Discv5.Bucket.ARM64.pushed s k).mem.canWrite ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (16*k)+8#64) 8 = true) :
    PatchClassified base stop (Discv5.Bucket.ARM64.pushed s 1) (saveEvents s n) (Discv5.Bucket.ARM64.pushed s (n+1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have first := ih (by omega)
    have grants := loans (n+1) (by omega) (by omega)
    have next := prologue_pair (n+1) (by omega) (by omega) grants.1 running pc
      (stops ⟨n+2,by omega⟩ (by change 2 ≤ n+2; omega) (by change n+2 ≤ 6; omega))
      grants.2.1 grants.2.2.1 grants.2.2.2
    have classified := parent_single_classified next ⟨n+2,by omega⟩ grants.1 (by simp [Discv5.Bucket.ARM64.pushed, pc, sitePC, State.setPC, Nat.add_assoc])
    simpa [saveEvents] using first.append classified

theorem prologue_complete_classified {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 6 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    PatchClassified base stop s (prologueEvents s base) (Discv5.Bucket.ARM64.pushed s 6) := by
  have sa : (Discv5.Bucket.ARM64.stack s).base.toNat % 16 = 0 := by
    change (s.sp-96#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le lower]
    simp only [BitVec.toNat_ofNat]
    omega
  have loans := prologue_loans loaded separate sa writable
  have left : s.mem.canWrite (s.sp-96#64) 8 = true := by
    have w := writable 0 (by decide)
    simpa [Discv5.Bucket.ARM64.stack] using w
  have right : s.mem.canWrite (s.sp-96#64+8#64) 8 = true := by
    have w := writable 1 (by decide)
    simpa [Discv5.Bucket.ARM64.stack] using w
  have first := prologue_first loaded running pc (pc ▸ stops 0 (by decide)) (Discv5.Bucket.ARM64.sp_aligned aligned) left right
  have fp := prologue_fp loans.1 running pc (stops 1 (by decide))
  have ca := parent_single_classified first 0 loaded pc
  have cb := parent_single_classified fp 1 loans.1 (by simp [Discv5.Bucket.ARM64.firstPushed, State.advancePC, State.writeReg64, State.setMem, State.setPC,pc,sitePC])
  have rest := prologue_saves_classified 5 (by decide) running pc (fun i _ hi => stops i hi) loans.2
  simpa [prologueEvents] using (ca.append cb).append rest

theorem arg_run_classified (k : Nat) : ∀ (start : Nat) {base stop : Address} {s : State}
    (bound : start+k ≤ 8), ImageLoaded base s.mem → s.status = .Running →
    s.pc = sitePC base ⟨7+start,by omega⟩ →
    (∀ i : Site, 7 ≤ i.val → i.val ≤ 14 → sitePC base i ≠ stop) →
    ∃ t, PatchClassified base stop s (argEvents base start k) t ∧ t.pc = sitePC base ⟨7+start+k,by omega⟩ ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t = argApply start k s := by
  induction k with
  | zero =>
    intro start base stop s bound loaded running pc stops
    exact ⟨s,.done _,by simpa [argEvents] using pc,rfl,rfl,rfl,rfl⟩
  | succ k ih =>
    intro start base stop s bound loaded running pc stops
    let i : Fin 8 := ⟨start,by omega⟩
    let site : Site := ⟨7+start,by omega⟩
    let next : Site := ⟨7+(start+1),by omega⟩
    let op := argInstr i
    let u := argStep i s
    have dec : instructions[site.val]! = op := arg_decodes i
    have fetched : (program base).fetchMem s.mem s.pc = some op := by rw [pc]; simpa only [dec] using fetch_image loaded site
    have effect : (program base).evalInst op s = u := arg_step_effect base i s
    have frame := arg_step_frame i s
    have upc : u.pc = sitePC base next := by
      rw [frame.1,pc]
      simp only [sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
      congr 1
    have um : u.mem = s.mem := frame.2.1
    have us : u.status = s.status := frame.2.2.1
    have usp : u.sp = s.sp := frame.2.2.2
    obtain ⟨t,rest,tpc,tm,ts,tsp,teq⟩ := ih (start+1) (by omega) (um ▸ loaded) (us.trans running) upc stops
    have first : Replay base stop s [observe s op] u := by
      have h := Replay.next running (pc ▸ stops site (by change 7 ≤ 7+start; omega) (by change 7+start ≤ 14; omega)) fetched
        (Replay.done ((program base).evalInst op s))
      simpa only [effect] using h
    have event : observe s op = ⟨sitePC base site,none,none⟩ := by
      simp [op,argInstr,observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,pc,site]
    have classified := parent_single_classified first site loaded pc
    rw [event] at classified
    refine ⟨t,?_,?_,tm.trans um,ts.trans us,tsp.trans usp,?_⟩
    · simpa [argEvents,site,sitePC] using classified.append rest
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tpc
    · simpa [argApply,show start < 8 by omega] using teq

theorem entry_to_find_classified {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    ∃ t, PatchClassified base stop s (prologueEvents s base ++ argEvents base 0 8) t ∧
      t.pc = sitePC base (15 : Site) := by
  have run := prologue_complete_classified loaded running pc (fun i hi => stops i (by omega)) lower aligned separate writable
  let u := Discv5.Bucket.ARM64.pushed s 6
  have image : ImageLoaded base u.mem := prologue_image_after 6 (by decide) loaded separate
  have live : u.status = .Running := running
  have upc : u.pc = sitePC base (7 : Site) := by
    have pc0 : s.pc = base := by simpa [sitePC] using pc
    simp [u,Discv5.Bucket.ARM64.pushed,State.setPC,pc0,sitePC]
    rfl
  have midStops : ∀ i : Site, 7 ≤ i.val → i.val ≤ 14 → sitePC base i ≠ stop := by
    intro i _ hi; exact stops i hi
  obtain ⟨t,rest,tpc,_,_,_,_⟩ := arg_run_classified 8 0 (by decide) image live upc midStops
  exact ⟨t,run.append rest,tpc⟩

end Discv5.SessionPut.ARM64
