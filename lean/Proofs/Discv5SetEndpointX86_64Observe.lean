import Models.Discv5SetEndpointX86_64Public
import Proofs.Discv5SetEndpointX86_64PathGrants

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem wrapper_fetch_member {base : Val} {s : Cpu} {i : Instr}
    (h : fetch base s = some i) : i ∈ instructions := by
  unfold fetch decode at h
  dsimp only at h
  split at h
  · cases found : (encodings.find? (fun form =>
        (List.drop (s.rip-base).toNat (memoryImage base s.mem)).take form.1.length == form.1)) with
    | none =>
      simp only [found, Option.map_none] at h
      cases h
    | some form =>
      simp only [found, Option.map_some, Option.some.injEq] at h
      subst i
      exact List.mem_map.mpr ⟨form, List.mem_of_find?_eq_some found, rfl⟩
  · contradiction

theorem entry_fetch_member {base : Val} {s : Cpu} {i : Instr}
    (h : Discv5.EntrySet.X86_64.fetch base s = some i) : i ∈ Discv5.EntrySet.X86_64.instructions := by
  unfold Discv5.EntrySet.X86_64.fetch Discv5.EntrySet.X86_64.decode at h
  dsimp only at h
  split at h
  · cases found : (Discv5.EntrySet.X86_64.encodings.find? (fun form =>
        (List.drop (s.rip-base).toNat (Discv5.EntrySet.X86_64.memoryImage base s.mem)).take form.1.length == form.1)) with
    | none =>
      simp only [found, Option.map_none] at h
      cases h
    | some form =>
      simp only [found, Option.map_some, Option.some.injEq] at h
      subst i
      exact List.mem_map.mpr ⟨form, List.mem_of_find?_eq_some found, rfl⟩
  · contradiction


theorem wrapper_observe_patch (s : Cpu) (m : Mem) {i : Instr} (listed : i ∈ instructions) :
    observe {s with mem := m} i = observe s i := by
  simp only [instructions, encodings, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem entry_observe_patch (s : Cpu) (m : Mem) {i : Instr}
    (listed : i ∈ Discv5.EntrySet.X86_64.instructions) :
    Discv5.EntrySet.X86_64.observe {s with mem := m} i = Discv5.EntrySet.X86_64.observe s i := by
  simp only [Discv5.EntrySet.X86_64.instructions, Discv5.EntrySet.X86_64.encodings, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem copy_observe_patch (s : Cpu) (m : Mem) (i : Instr) :
    Discv5.Copy.X86_64.observe {s with mem := m} i = Discv5.Copy.X86_64.observe s i := by
  unfold Discv5.Copy.X86_64.observe
  split <;> rfl

theorem store_observe_patch (s : Cpu) (m : Mem) (i : Instr) :
    Discv5.StoreBE.X86_64.observe {s with mem := m} i = Discv5.StoreBE.X86_64.observe s i := by
  unfold Discv5.StoreBE.X86_64.observe
  split <;> rfl


theorem peer_native_observation {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (away : PeerCodeAway base a) : nativeObservation base t = nativeObservation base s := by
  have w := peer_wrapper_fetch regs memory away.1
  have e := peer_entry_fetch regs memory away.2.1
  have c := peer_copy_fetch regs memory away.2.2.1
  have d := peer_store_fetch regs memory away.2.2.2
  unfold nativeObservation
  rw [w,e,c,d]
  cases fw : fetch base s with
  | some i =>
    have listed := wrapper_fetch_member fw
    dsimp only
    rw [regs, wrapper_observe_patch s t.mem listed]
  | none =>
    cases fe : Discv5.EntrySet.X86_64.fetch (entrySetTarget base) s with
    | some i =>
      have listed := entry_fetch_member fe
      dsimp only
      rw [regs, entry_observe_patch s t.mem listed]
    | none =>
      cases fc : Discv5.Copy.X86_64.fetch (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget base)) s with
      | some i =>
        dsimp only
        rw [regs,copy_observe_patch]
      | none =>
        cases fs : Discv5.StoreBE.X86_64.fetch (storeBETarget base) s with
        | none => rfl
        | some i => simp only [Option.map_some]; rw [regs,store_observe_patch]


/-- The actual fetched instruction's memory and instruction observation at each retirement. -/
theorem PeerSafeRun.observed_peer {base stop a : Val} {b : BitVec 8} {s t patched : Cpu} {n : Nat}
    (run : PeerSafeRun base stop a s n t) (away : PeerCodeAway base a)
    (regs : patched = {s with mem := patched.mem}) (memory : PeerReadEq patched.mem (s.mem.write a b)) :
    ∃ finish trace, ObservedNativeRun base stop s trace t ∧
      ObservedNativeRun base stop patched trace finish ∧ trace.length = n ∧
      finish = {t with mem := finish.mem} ∧ PeerReadEq finish.mem (t.mem.write a b) := by
  induction run generalizing patched with
  | done => exact ⟨patched,[],.done _,.done _,rfl,regs,memory⟩
  | @next current finish n i running live fetched safe rest ih =>
    obtain ⟨stepProof,sameRegs,sameMem⟩ := peer_native_step regs memory live fetched away safe
    obtain ⟨last,trace,original,replayed,count,resultRegs,resultMem⟩ := ih sameRegs sameMem
    have pc := congrArg Cpu.rip regs
    have notStop : patched.rip ≠ stop := fun h => running (pc.symm.trans h)
    have patchedLive : patched.ms = none := (congrArg Cpu.ms regs).trans live
    have patchedFetch := (peer_native_fetch regs memory away.1 away.2.1 away.2.2.1 away.2.2.2).trans fetched
    have sameTrace := peer_native_observation regs memory away
    refine ⟨last,nativeObservation base current :: trace,.next i running live fetched original,?_,?_,resultRegs,resultMem⟩
    · rw [← sameTrace]
      exact .next i notStop patchedLive patchedFetch replayed
    · simp [count]

theorem completed_observed_peer_suffix {g : Grants} {initial finish mid : Cpu} {events : List Event}
    {a : Val} {b : BitVec 8} {n : Nat} (entry : Entry g initial)
    (done : Completed g initial finish events)
    (prior : NativeRun initial.rip (continuation initial) initial n mid)
    (outside : PeerOutside initial a) :
    ∃ k patchedFinish trace,
      ObservedNativeRun initial.rip (continuation initial) mid trace finish ∧
      ObservedNativeRun initial.rip (continuation initial) {mid with mem := mid.mem.write a b} trace patchedFinish ∧
      trace.length = k ∧ n+k = events.length ∧
      patchedFinish = {finish with mem := patchedFinish.mem} ∧
      PeerReadEq patchedFinish.mem (finish.mem.write a b) := by
  have safe := granted_replay entry outside done.1 entry.directionClear (completed_granted entry done)
  obtain ⟨k,suffix,count⟩ := safe.extension prior done.2.1
  obtain ⟨patchedFinish,trace,left,right,length,regs,memory⟩ :=
    suffix.observed_peer (patched := {mid with mem := mid.mem.write a b}) (b := b)
      (outside_code_away entry outside) rfl (fun _ => rfl)
  exact ⟨k,patchedFinish,trace,left,right,length,count,regs,memory⟩


theorem observation_wrapper {base : Val} {s : Cpu} {i : Instr} (f : fetch base s = some i) :
    nativeObservation base s = some (eventAccess (.caller (observe s i))) := by
  simp [nativeObservation,f]

theorem observation_entry {g : Grants} {initial current : Cpu} {i : Instr}
    (entry : Entry g initial)
    (f : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) current = some i) :
    nativeObservation initial.rip current = some (eventAccess (.entrySet (.caller (Discv5.EntrySet.X86_64.observe current i)))) := by
  have inChild := in_entry_of_fetch entry f
  have noCaller := no_caller_fetch entry (fun h => caller_entry_apart entry _ h inChild)
  simp [nativeObservation,noCaller,f]

theorem observation_copy {g : Grants} {initial current : Cpu} {i : Instr}
    (entry : Entry g initial)
    (f : Discv5.Copy.X86_64.fetch (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip)) current = some i) :
    nativeObservation initial.rip current = some (eventAccess (.entrySet (.copy (Discv5.Copy.X86_64.observe current i)))) := by
  have inChild := in_copy_of_fetch entry f
  have noCaller := no_caller_fetch entry (fun h => caller_copy_apart entry _ h inChild)
  have noEntry : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) current = none := by
    cases h : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) current with
    | none => rfl
    | some instr => exact (entry_codes_apart entry _ (in_entry_of_fetch entry h) inChild).elim
  simp [nativeObservation,noCaller,noEntry,f]

theorem observation_store {g : Grants} {initial current : Cpu} {i : Instr}
    (entry : Entry g initial)
    (f : Discv5.StoreBE.X86_64.fetch (storeBETarget initial.rip) current = some i) :
    nativeObservation initial.rip current = some (eventAccess (.storeBE (Discv5.StoreBE.X86_64.observe current i))) := by
  have inChild := in_store_of_fetch entry f
  have noCaller := no_caller_fetch entry (fun h => caller_store_apart entry _ h inChild)
  have noChild := no_entry_native_fetch entry inChild
  unfold Discv5.EntrySet.X86_64.nativeFetch at noChild
  cases fe : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) current with
  | some j => simp [fe] at noChild
  | none =>
    have noCopy : Discv5.Copy.X86_64.fetch (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip)) current = none := by
      simpa [fe] using noChild
    simp [nativeObservation,noCaller,fe,noCopy,f]

theorem ObservedNativeRun.append {base stop : Val} {s t u : Cpu} {left right : List (Option Access)}
    (one : ObservedNativeRun base stop s left t) (two : ObservedNativeRun base stop t right u) :
    ObservedNativeRun base stop s (left ++ right) u := by
  induction one with
  | done => exact two
  | next i running live fetched rest ih => exact .next i running live fetched (ih two)

theorem observed_one {base stop a : Val} {s t : Cpu} {event : Access}
    (one : PeerSafeRun base stop a s 1 t) (observed : nativeObservation base s = some event) :
    ObservedNativeRun base stop s [some event] t := by
  cases one with
  | next i running live fetched safe rest =>
    cases rest with
    | done => simpa [observed] using (ObservedNativeRun.next i running live fetched (.done _))


theorem observed_copy_retires {g : Grants} {initial current final : Cpu} {a stop : Val}
    {events : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial)
    (outside : PeerOutside initial a)
    (run : Discv5.Copy.X86_64.Retires
      (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip)) stop current events final)
    (clear : current.flags.df = false)
    (granted : AllGranted g initial (events.map (fun e => .entrySet (.copy e)))) :
    ObservedNativeRun initial.rip (continuation initial) current
      (events.map (fun e => some (eventAccess (.entrySet (.copy e))))) final := by
  induction run with
  | done => exact .done _
  | @next state final instr tail live away fetched rest ih =>
    have head : EventGranted g initial (.entrySet (.copy (Discv5.Copy.X86_64.observe state instr))) := by
      apply granted; simp
    have tailGrant : AllGranted g initial (tail.map (fun e => .entrySet (.copy e))) := by
      intro e member
      apply granted e
      simp only [List.map_cons,List.mem_cons]
      exact Or.inr member
    have nextClear : (step instr state).flags.df = false :=
      (Discv5.Copy.X86_64.Retires.next live away fetched (.done _)).forward clear
    have first := observed_one (granted_copy_retirement entry outside live clear fetched head) (observation_copy entry fetched)
    have remaining := ih nextClear tailGrant
    simpa using first.append remaining

theorem observed_store_retires {g : Grants} {initial current final : Cpu} {a : Val}
    {events : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (outside : PeerOutside initial a)
    (run : Discv5.StoreBE.X86_64.Retires (storeBETarget initial.rip) events current final)
    (leaf : ∀ e ∈ events, e.leaf = true) (granted : AllGranted g initial (events.map Event.storeBE)) :
    ObservedNativeRun initial.rip (continuation initial) current
      (events.map (fun e => some (eventAccess (.storeBE e)))) final := by
  induction run with
  | stop => exact .done _
  | @next state final instr tail live fetched rest ih =>
    have head : EventGranted g initial (.storeBE (Discv5.StoreBE.X86_64.observe state instr)) := by
      apply granted; simp
    have tailGrant : AllGranted g initial (tail.map Event.storeBE) := by
      intro e member
      apply granted e
      simp only [List.map_cons,List.mem_cons]
      exact Or.inr member
    have headLeaf : (Discv5.StoreBE.X86_64.observe state instr).leaf = true := leaf _ (by simp)
    have tailLeaf : ∀ e ∈ tail, e.leaf = true := by
      intro e member
      exact leaf e (by simp [member])
    have first := observed_one (granted_store_retirement entry outside live fetched headLeaf head) (observation_store entry fetched)
    have remaining := ih tailLeaf tailGrant
    simpa using first.append remaining

theorem observed_entry_replay {g : Grants} {initial current final : Cpu} {a stop : Val}
    {events : List Discv5.EntrySet.X86_64.Event} (entry : Entry g initial)
    (outside : PeerOutside initial a)
    (run : Discv5.EntrySet.X86_64.Replay (entrySetTarget initial.rip) stop current events final)
    (clear : current.flags.df = false)
    (granted : AllGranted g initial (events.map Event.entrySet)) :
    ObservedNativeRun initial.rip (continuation initial) current
      (events.map (fun e => some (eventAccess (.entrySet e)))) final := by
  induction run with
  | done => exact .done _
  | @next state final tail i live away pc fetched rest ih =>
    have head : EventGranted g initial (.entrySet (.caller (Discv5.EntrySet.X86_64.observe state (Discv5.EntrySet.X86_64.instructionAt i)))) := by
      apply granted
      simp
    have tailGrant : AllGranted g initial (tail.map Event.entrySet) := by
      intro e member
      apply granted e
      simp only [List.map_cons,List.mem_cons]
      exact Or.inr member
    have nextClear : (step (Discv5.EntrySet.X86_64.instructionAt i) state).flags.df = false := by
      exact ((Discv5.EntrySet.X86_64.endpoint_step_ambient state _ (Discv5.EntrySet.X86_64.own_ordinary i)).2.2.1).trans clear
    have first := observed_one (granted_entry_retirement entry outside live fetched head) (observation_entry entry fetched)
    have remaining := ih nextClear tailGrant
    simpa using first.append remaining
  | @copy state mid final tail copied i site pc link native rest ih =>
    have copiedGrant : AllGranted g initial (copied.map (fun e => .entrySet (.copy e))) := by
      intro e member
      apply granted e
      simp only [List.map_append,List.mem_append]
      left
      simpa [List.map_map, Function.comp_def] using member
    have tailGrant : AllGranted g initial (tail.map Event.entrySet) := by
      intro e member
      apply granted e
      simp only [List.map_append,List.mem_append]
      exact Or.inr member
    have childRun : Discv5.Copy.X86_64.Retires
        (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip))
        (Discv5.Copy.X86_64.continuation state) state copied mid := by
      simpa [pc] using native.1
    have nextClear := childRun.forward clear
    have first := observed_copy_retires entry outside childRun clear copiedGrant
    have remaining := ih nextClear tailGrant
    simpa [List.map_append,List.map_map,Function.comp_def] using first.append remaining

theorem observed_replay {g : Grants} {initial current final : Cpu} {a : Val}
    {events : List Event} (entry : Entry g initial) (outside : PeerOutside initial a)
    (run : Replay g initial.rip (continuation initial) current events final)
    (clear : current.flags.df = false) (granted : AllGranted g initial events) :
    ObservedNativeRun initial.rip (continuation initial) current
      (events.map (fun e => some (eventAccess e))) final := by
  induction run with
  | done => exact .done _
  | @next state final tail i live away pc fetched rest ih =>
    have head : EventGranted g initial (.caller (observe state (instructionAt i))) := granted _ (by simp)
    have tailGrant : AllGranted g initial tail := by
      intro e member
      exact granted e (by simp [member])
    have nextClear : (step (instructionAt i) state).flags.df = false := by
      exact ((Discv5.EntrySet.X86_64.endpoint_step_ambient state _ (wrapper_ordinary i)).2.2.1).trans clear
    have first := observed_one (granted_wrapper_retirement outside away live fetched head) (observation_wrapper fetched)
    have remaining := ih nextClear tailGrant
    simpa using first.append remaining
  | @entrySet state mid final tail child i site pc link ready native rest ih =>
    have childGrant : AllGranted g initial (child.map Event.entrySet) := by
      intro e member
      exact granted e (List.mem_append_left _ member)
    have tailGrant : AllGranted g initial tail := by
      intro e member
      exact granted e (List.mem_append_right _ member)
    have childRun : Discv5.EntrySet.X86_64.Replay (entrySetTarget initial.rip)
        (Discv5.EntrySet.X86_64.continuation state) state child mid := by
      simpa [pc] using native.1
    have nextClear := Discv5.EntrySet.X86_64.endpoint_replay_clear childRun clear
    have first := observed_entry_replay entry outside childRun clear childGrant
    have remaining := ih nextClear tailGrant
    simpa [List.map_append,List.map_map,Function.comp_def] using first.append remaining
  | @storeBE state mid final tail child pc link ready native rest ih =>
    have childGrant : AllGranted g initial (child.map Event.storeBE) := by
      intro e member
      exact granted e (List.mem_append_left _ member)
    have tailGrant : AllGranted g initial tail := by
      intro e member
      exact granted e (List.mem_append_right _ member)
    have leaf : ∀ e ∈ child, e.leaf = true := by
      intro e member
      exact ((_root_.X86_64.discv5_store_be.equal.memorySafety _ state mid child ready native).1 e member).1
    have preserved := (_root_.X86_64.discv5_store_be.equal.abi _ state mid child ready native).2.1
    have df := congrArg (fun x => x.2.2.2.2.2.1) preserved
    have nextClear := df.trans clear
    have first := observed_store_retires entry outside native.retires leaf childGrant
    have remaining := ih nextClear tailGrant
    simpa [List.map_append,List.map_map,Function.comp_def] using first.append remaining


theorem ObservedNativeRun.extension {base stop : Val} {s t u : Cpu} {trace : List (Option Access)} {n : Nat}
    (full : ObservedNativeRun base stop s trace t) (candidate : NativeRun base stop s n u)
    (finished : t.rip = stop) : ObservedNativeRun base stop u (trace.drop n) t := by
  induction full generalizing n u with
  | done =>
    cases candidate with
    | done => exact .done _
    | next running _ _ => exact (running finished).elim
  | @next state final tail i running live fetched rest ih =>
    cases candidate with
    | done => exact .next i running live fetched rest
    | next _ step following =>
      have eq := (NativeStep.step i live fetched).deterministic step
      cases eq
      simpa using ih following finished

theorem ObservedNativeRun.trace_unique {base stop : Val} {s t u : Cpu} {left right : List (Option Access)}
    (one : ObservedNativeRun base stop s left t) (two : ObservedNativeRun base stop s right u)
    (endOne : t.rip = stop) (endTwo : u.rip = stop) : left = right := by
  induction one generalizing u right with
  | done =>
    cases two with
    | done => rfl
    | next _ running _ _ _ => exact (running endOne).elim
  | @next state final tail i running live fetched rest ih =>
    cases two with
    | done => exact (running endTwo).elim
    | next j _ live' fetched' following =>
      have inst : i = j := Option.some.inj (fetched.symm.trans fetched')
      subst j
      exact congrArg (List.cons (nativeObservation base state)) (ih following endOne endTwo)

theorem completed_exact_observed_peer_suffix {g : Grants} {initial finish mid : Cpu} {events : List Event}
    {a : Val} {b : BitVec 8} {n : Nat} (entry : Entry g initial)
    (done : Completed g initial finish events)
    (prior : NativeRun initial.rip (continuation initial) initial n mid)
    (outside : PeerOutside initial a) :
    ∃ patchedFinish,
      ObservedNativeRun initial.rip (continuation initial) {mid with mem := mid.mem.write a b}
        ((events.map (fun e => some (eventAccess e))).drop n) patchedFinish ∧
      patchedFinish = {finish with mem := patchedFinish.mem} ∧
      PeerReadEq patchedFinish.mem (finish.mem.write a b) := by
  have run := observed_replay entry outside done.1 entry.directionClear (completed_granted entry done)
  have expected := run.extension prior done.2.1
  obtain ⟨k,last,trace,original,patched,_,_,regs,memory⟩ :=
    completed_observed_peer_suffix entry done prior outside (b := b)
  have same := ObservedNativeRun.trace_unique original expected done.2.1 done.2.1
  rw [← same]
  exact ⟨last,patched,regs,memory⟩

end Discv5.SetEndpoint.X86_64
