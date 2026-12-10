import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64Refresh

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def updateFor (s : State) (enr : EthLib.Networking.Enr.Enr) (m : Memory) : Decision → Memory
  | .omit | .retain _ => m
  | .refresh i _ => writeRecord s enr i m
  | .install i _ _ _ =>
    writeRecord s enr i (refreshedSchedule s (stampSlot s i (tagSlot s i (selectedBucket s enr)
      (Discv5.Zero.ARM64.fill m (slotAddress (view s) i) 448))))

def Materializes (s : State) (enr : EthLib.Networking.Enr.Enr) (m : Memory) : Decision → Prop
  | .omit | .retain _ => StackFrame s m
  | .refresh i ep | .install i _ _ ep =>
    i<442 ∧ ∃ prepared, StackFrame s prepared ∧
      Discv5.ENREndpoint.ARM64.readEndpoint prepared (endpointBase s) = ep ∧
      m = updateFor s enr prepared (reference (view s) (decodedRecord s enr)) ∧ CommitFrame s i m

structure Executed (s t : State) (enr : EthLib.Networking.Enr.Enr) (events : List Event) : Prop where
  completed : Completed s t events
  sp : t.sp=s.sp
  nonvolatile : ∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)
  value : t.readReg64 .x0 = resultFor s (reference (view s) (decodedRecord s enr))
  effects : Materializes s enr t.mem (reference (view s) (decodedRecord s enr))

theorem reference_route {s : State} (entry : Entry s enr) :
    reference (view s) (decodedRecord s enr) =
      if (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 = 0#64 ∨
          (view s).localId = (decodedRecord s enr).id then .omit
      else
        match findIndex s enr with
        | some i =>
          if ((view s).slots i).sequence.toNat < enr.seq.toNat && knownPermitted s i
          then .refresh i (expectedEndpoint s) else .retain i
        | none =>
          if fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 then
            match chosenSlot s (selectedBucket s enr) with
            | none => .omit
            | some i => .install i (chosenKind s (selectedBucket s enr)) ((selectedBucket s enr).truncate 8)
                (expectedEndpoint s)
          else .omit := by
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  unfold reference
  change (match udpProjection enr with | .error _ => Decision.omit | .ok (selected, ep) => _) = _
  rw [projected]
  dsimp only
  by_cases h : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 = 0#64 ∨
      (view s).localId = (decodedRecord s enr).id
  · have h' : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 = 0 ∨
        (view s).localId = (decodedRecord s enr).id := by simpa using h
    simp only [if_pos h, if_pos h']
  · have h' : ¬((Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 = 0 ∨
        (view s).localId = (decodedRecord s enr).id) := by simpa using h
    simp only [if_neg h, if_neg h']
    show (match findIndex s enr with | some _ => _ | none => _) = _
    cases found : findIndex s enr
    · change (if fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 then
          selectFree (view s) (selectedBucket s enr) (expectedEndpoint s) else .omit) = _
      by_cases admitted : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true
      · rw [if_pos admitted,if_pos admitted]
        unfold selectFree chosenSlot chosenKind countView
        dsimp only
        split <;> rfl
      · rw [if_neg admitted,if_neg admitted]
    · rfl

theorem read_only_outcome {s t : State} {events : List Event} (completed : Completed s t events)
    (sp : t.sp=s.sp)
    (abi : ∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r))
    (frame : StackFrame s t.mem) (ref : reference (view s) (decodedRecord s enr) = d)
    (readonly : d = .omit ∨ ∃ i, d = .retain i)
    (value : t.readReg64 .x0 = resultFor s d) : Executed s t enr events := by
  refine ⟨completed,sp,abi,ref.symm ▸ value,?_⟩
  rw [ref]
  rcases readonly with rfl | ⟨i,rfl⟩ <;> exact frame

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A permitted refresh completes the actual copy suffix, preserving the
caller frame and using the endpoint computed before the table mutation. -/
theorem execute_known_refresh_prepared {s u : State} {i : Nat} (entry : Entry s enr)
    (children : CheckedChildren) (phase : KnownFitsPhase s u i)
    (allowed : knownPermitted s i = true) (fit : i < 442) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧
      t.pc = continuation s ∧ t.status = .Running ∧
      t.readReg64 .x0 = slotAddress (view s) i ∧
      t.mem = writeRecord s enr i u.mem ∧ CommitFrame s i t.mem ∧
      StackFrame s u.mem ∧
      Discv5.ENREndpoint.ARM64.readEndpoint u.mem (endpointBase s) = expectedEndpoint s ∧
      t.sp = s.sp ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      ∃ v head tail, events=head++tail ∧ Replay s.pc (continuation s) u head v ∧
        Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 := by
  obtain ⟨t,events,run,pc,live,value,memory,frame,sp,abi,witness⟩ :=
    commit_record_prepared entry children fit (known_commit phase allowed)
  exact ⟨t,events,run,pc,live,value,memory,frame,phase.frame,phase.endpoint,sp,abi,witness⟩

/-- Projection preserving the established refresh interface. -/
theorem execute_known_refresh {s u : State} {i : Nat} (entry : Entry s enr)
    (children : CheckedChildren) (phase : KnownFitsPhase s u i)
    (allowed : knownPermitted s i = true) (fit : i < 442) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧
      t.pc = continuation s ∧ t.status = .Running ∧
      t.readReg64 .x0 = slotAddress (view s) i ∧
      t.mem = writeRecord s enr i u.mem ∧ CommitFrame s i t.mem ∧
      StackFrame s u.mem ∧
      Discv5.ENREndpoint.ARM64.readEndpoint u.mem (endpointBase s) = expectedEndpoint s ∧
      t.sp = s.sp ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨t,events,run,pc,live,value,memory,frame,prepared,endpoint,sp,abi,_⟩ :=
    execute_known_refresh_prepared entry children phase allowed fit
  exact ⟨t,events,run,pc,live,value,memory,frame,prepared,endpoint,sp,abi⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Finish a known-node refresh from the routing decision, including the
actual linked IP admission call and all four copy calls. -/
theorem execute_known_route_refresh_prepared {s u : State} {i : Nat} {prior : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (before : Replay s.pc (continuation s) s prior u)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat)
    (allowed : knownPermitted s i = true)
    (referenceIs : reference (view s) (decodedRecord s enr) = .refresh i (expectedEndpoint s)) :
    ∃ t events, Executed s t enr events ∧
      ∃ v first last, events=first++last ∧ Replay s.pc (continuation s) s first v ∧
        Replay s.pc (continuation s) v last t ∧ CopySetup s v i 144 (recordPayload s) 103 := by
  have fit : i < 442 := find_in_range (table := view s) (record := decodedRecord s enr) known
  obtain ⟨v,head,run,ready⟩ := known_fit_route entry children phase known fresh
  obtain ⟨t,tail,copy,pc,live,value,memory,frame,prepared,endpoint,sp,abi,
    w,first,last,split,headRun,tailRun,setup⟩ :=
    execute_known_refresh_prepared entry children ready allowed fit
  refine ⟨t, prior ++ (head ++ tail), ⟨⟨before.append (run.append copy),pc,live⟩,sp,abi,?_,?_⟩,?_⟩
  · simpa [referenceIs, resultFor] using value
  · rw [referenceIs]
    refine ⟨fit,v.mem,prepared,endpoint,?_,frame⟩
    simpa [referenceIs, updateFor] using memory
  · refine ⟨w,_,last,?_,before.append (run.append headRun),tailRun,setup⟩
    simp [split,List.append_assoc]

/-- Projection preserving the established known-route interface. -/
theorem execute_known_route_refresh {s u : State} {i : Nat} {prior : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (before : Replay s.pc (continuation s) s prior u)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat)
    (allowed : knownPermitted s i = true)
    (referenceIs : reference (view s) (decodedRecord s enr) = .refresh i (expectedEndpoint s)) :
    ∃ t events, Executed s t enr events := by
  obtain ⟨t,events,done,_⟩ := execute_known_route_refresh_prepared entry children before phase known fresh allowed referenceIs
  exact ⟨t,events,done⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- For a non-local record, the reference selects the same permitted
known-node refresh as the linked machine-code route. -/
theorem execute_known_refresh_reference {s u : State} {i : Nat} {prior : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (before : Replay s.pc (continuation s) s prior u)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat)
    (allowed : knownPermitted s i = true) :
    ∃ t events, Executed s t enr events := by
  apply execute_known_route_refresh entry children before phase known fresh allowed
  rw [reference_route entry]
  simp [phase.endpointAvailable, foreign, known, fresh, allowed]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Complete all routing outcomes for an already-known non-local node. -/
theorem execute_known_route_prepared {s u : State} {i : Nat} {prior : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (before : Replay s.pc (continuation s) s prior u)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) :
    ∃ t events, Executed s t enr events ∧
      ∀ j endpoint, reference (view s) (decodedRecord s enr) = .refresh j endpoint →
        ∃ v first last, events=first++last ∧ Replay s.pc (continuation s) s first v ∧
          Replay s.pc (continuation s) v last t ∧ CopySetup s v j 144 (recordPayload s) 103 := by
  by_cases fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat
  · by_cases allowed : knownPermitted s i = true
    · have ref : reference (view s) (decodedRecord s enr) = .refresh i (expectedEndpoint s) := by
        rw [reference_route entry]
        simp [phase.endpointAvailable, foreign, known, fresh, allowed]
      obtain ⟨t,events,done,witness⟩ := execute_known_route_refresh_prepared entry children before phase known fresh allowed ref
      refine ⟨t,events,done,?_⟩
      intro j endpoint equal
      rw [ref] at equal
      cases equal
      exact witness
    · have denied : knownPermitted s i = false := by cases h : knownPermitted s i <;> simp_all
      obtain ⟨v,head,run,ready⟩ := known_fit_route entry children phase known fresh
      obtain ⟨t,tail,finish,pc,live,value,frame,sp,abi⟩ := retain_denied entry ready denied
      have ref : reference (view s) (decodedRecord s enr) = .retain i := by
        rw [reference_route entry]
        simp [phase.endpointAvailable, foreign, known, fresh, denied]
      refine ⟨t,prior ++ (head ++ tail),?_,?_⟩
      · exact read_only_outcome ⟨before.append (run.append finish),pc,live⟩ sp abi frame ref
          (Or.inr ⟨i,rfl⟩) value
      · intro j endpoint impossible
        rw [ref] at impossible
        cases impossible
  · obtain ⟨t,tail,finish,pc,live,value,frame,sp,abi⟩ := retain_stale entry phase known (by omega)
    have ref : reference (view s) (decodedRecord s enr) = .retain i := by
      rw [reference_route entry]
      simp [phase.endpointAvailable, foreign, known, fresh]
    refine ⟨t,prior ++ tail,?_,?_⟩
    · exact read_only_outcome ⟨before.append finish,pc,live⟩ sp abi frame ref
        (Or.inr ⟨i,rfl⟩) value
    · intro j endpoint impossible
      rw [ref] at impossible
      cases impossible

/-- Projection preserving the established known-node route interface. -/
theorem execute_known_route {s u : State} {i : Nat} {prior : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (before : Replay s.pc (continuation s) s prior u)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) :
    ∃ t events, Executed s t enr events := by
  obtain ⟨t,events,done,_⟩ := execute_known_route_prepared entry children before phase known foreign
  exact ⟨t,events,done⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- Complete admission, slot selection, and record installation for a new
non-local node, including rejection when no slot is available. -/
theorem execute_new_route_prepared {s u : State} {prior : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (before : Replay s.pc (continuation s) s prior u)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) :
    ∃ t events, Executed s t enr events ∧
      ∀ i marker bucket endpoint, reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint →
        ∃ v first last, events=first++last ∧ Replay s.pc (continuation s) s first v ∧
          Replay s.pc (continuation s) v last t ∧ CopySetup s v i 144 (recordPayload s) 103 := by
  obtain ⟨v,head,run,ready⟩ := new_fit_route entry children phase new
  cases allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 with
  | false =>
    have admitted : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0#64 = false := by simpa using allowed
    obtain ⟨t,tail,finish,pc,live,value,frame,sp,abi⟩ := reject_new_fit entry ready allowed
    have ref : reference (view s) (decodedRecord s enr) = .omit := by
      rw [reference_route entry]
      simp [phase.endpointAvailable,foreign,new,admitted]
    refine ⟨t,prior ++ (head ++ tail),?_,?_⟩
    · exact read_only_outcome ⟨before.append (run.append finish),pc,live⟩ sp abi frame ref
        (Or.inl rfl) value
    · intro i marker bucket endpoint impossible
      rw [ref] at impossible
      cases impossible
  | true =>
    have admitted : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0#64 = true := by simpa using allowed
    obtain ⟨w,middle,select,selected⟩ := selected_slot entry children ready allowed
    cases chosen : chosenSlot s (selectedBucket s enr) with
    | none =>
      obtain ⟨t,tail,finish,pc,live,value,frame,sp,abi⟩ := reject_no_slot entry selected chosen
      have ref : reference (view s) (decodedRecord s enr) = .omit := by
        rw [reference_route entry]
        simp [phase.endpointAvailable,foreign,new,admitted,chosen]
      refine ⟨t,prior ++ (head ++ (middle ++ tail)),?_,?_⟩
      · exact read_only_outcome ⟨before.append (run.append (select.append finish)),pc,live⟩ sp abi frame ref
          (Or.inl rfl) value
      · intro i marker bucket endpoint impossible
        rw [ref] at impossible
        cases impossible
    | some i =>
      have fit := chosen_in_range chosen
      obtain ⟨x,installEvents,install,copyReady,installed⟩ := install_ready entry children selected chosen
      obtain ⟨t,tail,finish,pc,live,value,memory,frame,sp,abi,
        v,first,last,split,headRun,tailRun,setup⟩ := commit_record_prepared entry children fit copyReady
      have ref : reference (view s) (decodedRecord s enr) =
          .install i (chosenKind s (selectedBucket s enr)) ((selectedBucket s enr).truncate 8) (expectedEndpoint s) := by
        rw [reference_route entry]
        simp [phase.endpointAvailable,foreign,new,admitted,chosen]
      refine ⟨t,prior ++ (head ++ (middle ++ (installEvents ++ tail))),⟨
        ⟨before.append (run.append (select.append (install.append finish))),pc,live⟩,sp,abi,?_,?_⟩,?_⟩
      · simpa [ref,resultFor] using value
      · rw [ref]
        refine ⟨fit,w.mem,selected.frame,selected.endpoint,?_,frame⟩
        simpa [ref,updateFor,installed] using memory
      · intro j marker bucket endpoint equal
        rw [ref] at equal
        cases equal
        refine ⟨v,_,last,?_,before.append (run.append (select.append (install.append headRun))),tailRun,setup⟩
        simp [split,List.append_assoc]

/-- Projection preserving the established new-node route interface. -/
theorem execute_new_route {s u : State} {prior : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (before : Replay s.pc (continuation s) s prior u)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) :
    ∃ t events, Executed s t enr events := by
  obtain ⟨t,events,done,_⟩ := execute_new_route_prepared entry children before phase new foreign
  exact ⟨t,events,done⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Every entry satisfying the declared boundary and checked-child assumptions
reaches the return continuation with the reference decision materialized. -/
theorem execute_prepared {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ t events, Executed s t enr events ∧
      (∀ i endpoint, reference (view s) (decodedRecord s enr) = .refresh i endpoint →
        ∃ v first last, events=first++last ∧ Replay s.pc (continuation s) s first v ∧
          Replay s.pc (continuation s) v last t ∧ CopySetup s v i 144 (recordPayload s) 103) ∧
      (∀ i marker bucket endpoint, reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint →
        ∃ v first last, events=first++last ∧ Replay s.pc (continuation s) s first v ∧
          Replay s.pc (continuation s) v last t ∧ CopySetup s v i 144 (recordPayload s) 103) := by
  obtain ⟨endpointState,endpointTrace,convert,endpoint⟩ := convert_endpoint entry children
  by_cases available : endpointState.readReg64 .x0 = 0#64
  · have missing : ∃ ep, udpProjection enr = .ok (0#64,ep) := by
      exact ⟨_,available ▸ endpoint.typed⟩
    obtain ⟨t,events,completed,value,frame,sp,abi⟩ := no_endpoint_result entry children missing
    obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
    have projected := udp_projection_eq layout
    have selected : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 = 0#64 := by
      obtain ⟨ep,heq⟩ := missing
      exact congrArg Prod.fst (Except.ok.inj (projected.symm.trans heq))
    have ref : reference (view s) (decodedRecord s enr) = .omit := by
      rw [reference_route entry]
      simp [selected]
    refine ⟨t,events,read_only_outcome completed sp abi frame ref (Or.inl rfl) value,?_,?_⟩
    · intro i endpoint impossible; rw [ref] at impossible; cases impossible
    · intro i marker bucket endpoint impossible; rw [ref] at impossible; cases impossible
  · obtain ⟨compared,equalTrace,comparison,self⟩ := compare_local entry children endpoint available
    have before := (prologue entry).append (convert.append comparison)
    by_cases localNode : (view s).localId = (decodedRecord s enr).id
    · have localId : (view s).localId = Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := localNode
      obtain ⟨t,tail,finish,pc,live,value,frame,sp,abi⟩ := reject_self entry self localId
      have ref : reference (view s) (decodedRecord s enr) = .omit := by
        rw [reference_route entry]
        simp [localNode]
      refine ⟨t,_,read_only_outcome ⟨before.append finish,pc,live⟩ sp abi frame ref (Or.inl rfl) value,?_,?_⟩
      · intro i endpoint impossible; rw [ref] at impossible; cases impossible
      · intro i marker bucket endpoint impossible; rw [ref] at impossible; cases impossible
    · have foreign : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := localNode
      obtain ⟨routed,routeEvents,routing,phase⟩ := route entry children self foreign
      have reached := before.append routing
      cases found : findIndex s enr with
      | none =>
        obtain ⟨t,events,done,install⟩ := execute_new_route_prepared entry children reached phase found localNode
        refine ⟨t,events,done,?_,install⟩
        intro i endpoint impossible
        rw [reference_route entry] at impossible
        simp [phase.endpointAvailable,localNode,found] at impossible
        split at impossible <;> simp_all
        split at impossible <;> simp_all
      | some i =>
        obtain ⟨t,events,done,refresh⟩ := execute_known_route_prepared entry children reached phase found localNode
        refine ⟨t,events,done,refresh,?_⟩
        intro j marker bucket endpoint impossible
        rw [reference_route entry] at impossible
        simp [phase.endpointAvailable,localNode,found] at impossible
        split at impossible <;> simp_all

/-- Projection preserving the established execution interface. -/
theorem execute {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ t events, Executed s t enr events := by
  obtain ⟨t,events,done,_,_⟩ := execute_prepared entry children
  exact ⟨t,events,done⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The witnessed execution changes only the private stack, the selected
routing-table slot and the refresh timer; permissions remain unchanged. -/
theorem Executed.memory_frame {s t : State} {events : List Event}
    (entry : Entry s enr) (run : Executed s t enr events) :
    (∀ a, ¬(stack s).Contains a → ¬(tableLoan s).Contains a →
      ¬(refreshLoan s).Contains a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) := by
  have effects := run.effects
  cases outcome : reference (view s) (decodedRecord s enr) with
  | «omit» =>
    rw [outcome] at effects
    exact ⟨fun a stack _ _ => effects.outside a stack,effects.perms⟩
  | retain i =>
    rw [outcome] at effects
    exact ⟨fun a stack _ _ => effects.outside a stack,effects.perms⟩
  | refresh i ep =>
    rw [outcome] at effects
    obtain ⟨fit,_,_,_,_,frame⟩ := effects
    exact ⟨fun a stack table timer => frame.outside a stack
      (fun selected => table (selected_table entry fit selected)) timer,frame.perms⟩
  | install i marker bucket ep =>
    rw [outcome] at effects
    obtain ⟨fit,_,_,_,_,frame⟩ := effects
    exact ⟨fun a stack table timer => frame.outside a stack
      (fun selected => table (selected_table entry fit selected)) timer,frame.perms⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Rejection and retained-record outcomes do not modify portable bytes. -/
theorem Executed.read_only {s t : State} {events : List Event}
    (run : Executed s t enr events)
    (readonly : reference (view s) (decodedRecord s enr) = .omit ∨
      ∃ i, reference (view s) (decodedRecord s enr) = .retain i) :
    (∀ a, ¬(stack s).Contains a → t.mem.cells a = s.mem.cells a) ∧
      ∀ a, t.mem.perm a = s.mem.perm a := by
  have effects := run.effects
  rcases readonly with omitted | ⟨i,retained⟩
  · rw [omitted] at effects
    exact ⟨effects.outside,effects.perms⟩
  · rw [retained] at effects
    exact ⟨effects.outside,effects.perms⟩

end Discv5.NodeAdd.ARM64
