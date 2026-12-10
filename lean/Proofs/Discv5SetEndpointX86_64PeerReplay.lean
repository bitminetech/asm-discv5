import Proofs.Discv5SetEndpointX86_64PeerDirection

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000

theorem PeerSafeRun.append {base stop a : Val} {s t u : Cpu} {n m : Nat}
    (left : PeerSafeRun base stop a s n t) (right : PeerSafeRun base stop a t m u) :
    PeerSafeRun base stop a s (n + m) u := by
  induction left with
  | done => simpa using right
  | @next current finish n i running live fetched safe rest ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (PeerSafeRun.next i running live fetched safe (ih right))

theorem granted_wrapper_retirement {g : Grants} {initial current : Cpu} {a : Val} {i : Instr}
    (outside : PeerOutside initial a) (running : current.rip ≠ continuation initial)
    (live : current.ms = none) (fetched : fetch initial.rip current = some i)
    (granted : EventGranted g initial (.caller (observe current i))) :
    PeerSafeRun initial.rip (continuation initial) a current 1 (step i current) := by
  have native : nativeFetch initial.rip current = some i := by simp [nativeFetch, fetched]
  exact .next i running live native (wrapper_safe_of_grant outside fetched granted) (.done _)

theorem granted_entry_retirement {g : Grants} {initial current : Cpu} {a : Val} {i : Instr}
    (entry : Entry g initial) (outside : PeerOutside initial a)
    (live : current.ms = none)
    (fetched : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) current = some i)
    (granted : EventGranted g initial (.entrySet (.caller (Discv5.EntrySet.X86_64.observe current i)))) :
    PeerSafeRun initial.rip (continuation initial) a current 1 (step i current) := by
  have inChild := in_entry_of_fetch entry fetched
  have noCaller : fetch initial.rip current = none := no_caller_fetch entry (fun h => caller_entry_apart entry _ h inChild)
  have running : current.rip ≠ continuation initial := by
    intro eq
    exact entry.returnOutside (entryCode initial) (by simp [codeRegions]) (eq ▸ inChild)
  have native : nativeFetch initial.rip current = some i := by
    simp [nativeFetch, noCaller, Discv5.EntrySet.X86_64.nativeFetch, fetched]
  exact .next i running live native (entry_safe_of_grant outside fetched granted) (.done _)

theorem granted_copy_retirement {g : Grants} {initial current : Cpu} {a : Val} {i : Instr}
    (entry : Entry g initial) (outside : PeerOutside initial a) (live : current.ms = none)
    (direction : current.flags.df = false)
    (fetched : Discv5.Copy.X86_64.fetch (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip)) current = some i)
    (granted : EventGranted g initial (.entrySet (.copy (Discv5.Copy.X86_64.observe current i)))) :
    PeerSafeRun initial.rip (continuation initial) a current 1 (step i current) := by
  have inChild := in_copy_of_fetch entry fetched
  have noCaller : fetch initial.rip current = none := no_caller_fetch entry (fun h => caller_copy_apart entry _ h inChild)
  have noEntry : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) current = none := by
    cases h : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) current with
    | none => rfl
    | some instr => exact (entry_codes_apart entry _ (in_entry_of_fetch entry h) inChild).elim
  have running : current.rip ≠ continuation initial := by
    intro eq
    exact entry.returnOutside (copyCode initial) (by simp [codeRegions]) (eq ▸ inChild)
  have native : nativeFetch initial.rip current = some i := by
    simp [nativeFetch, noCaller, Discv5.EntrySet.X86_64.nativeFetch, noEntry, fetched]
  exact .next i running live native (copy_safe_of_grant outside fetched direction granted) (.done _)

theorem granted_store_retirement {g : Grants} {initial current : Cpu} {a : Val} {i : Instr}
    (entry : Entry g initial) (outside : PeerOutside initial a) (live : current.ms = none)
    (fetched : Discv5.StoreBE.X86_64.fetch (storeBETarget initial.rip) current = some i)
    (leaf : (Discv5.StoreBE.X86_64.observe current i).leaf = true)
    (granted : EventGranted g initial (.storeBE (Discv5.StoreBE.X86_64.observe current i))) :
    PeerSafeRun initial.rip (continuation initial) a current 1 (step i current) := by
  have inChild := in_store_of_fetch entry fetched
  have noCaller : fetch initial.rip current = none := no_caller_fetch entry (fun h => caller_store_apart entry _ h inChild)
  have running : current.rip ≠ continuation initial := by
    intro eq
    exact entry.returnOutside (storeCode initial) (by simp [codeRegions]) (eq ▸ inChild)
  have native : nativeFetch initial.rip current = some i := by
    simp [nativeFetch, noCaller, no_entry_native_fetch entry inChild, fetched]
  exact .next i running live native (store_safe_of_grant outside fetched leaf granted) (.done _)

theorem granted_copy_retires {g : Grants} {initial current final : Cpu} {a stop : Val}
    {events : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial)
    (outside : PeerOutside initial a)
    (run : Discv5.Copy.X86_64.Retires
      (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip)) stop current events final)
    (clear : current.flags.df = false)
    (granted : AllGranted g initial (events.map (fun e => .entrySet (.copy e)))) :
    PeerSafeRun initial.rip (continuation initial) a current events.length final := by
  induction run with
  | done => exact .done _
  | @next state final instr tail live away fetched rest ih =>
    have head : EventGranted g initial (.entrySet (.copy (Discv5.Copy.X86_64.observe state instr))) := by
      apply granted
      simp
    have tailGrant : AllGranted g initial (tail.map (fun e => .entrySet (.copy e))) := by
      intro e member
      apply granted e
      simp only [List.map_cons,List.mem_cons]
      exact Or.inr member
    have nextClear : (step instr state).flags.df = false := by
      exact (Discv5.Copy.X86_64.Retires.next live away fetched (.done _)).forward clear
    have first := granted_copy_retirement entry outside live clear fetched head
    have remaining := ih nextClear tailGrant
    simpa [List.length_cons, Nat.add_comm] using first.append remaining

theorem granted_store_retires {g : Grants} {initial current final : Cpu} {a : Val}
    {events : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (outside : PeerOutside initial a)
    (run : Discv5.StoreBE.X86_64.Retires (storeBETarget initial.rip) events current final)
    (leaf : ∀ e ∈ events, e.leaf = true)
    (granted : AllGranted g initial (events.map Event.storeBE)) :
    PeerSafeRun initial.rip (continuation initial) a current events.length final := by
  induction run with
  | stop => exact .done _
  | @next state final instr tail live fetched rest ih =>
    have head : EventGranted g initial (.storeBE (Discv5.StoreBE.X86_64.observe state instr)) := by
      apply granted
      simp
    have tailGrant : AllGranted g initial (tail.map Event.storeBE) := by
      intro e member
      apply granted e
      simp only [List.map_cons,List.mem_cons]
      exact Or.inr member
    have headLeaf : (Discv5.StoreBE.X86_64.observe state instr).leaf = true := leaf _ (by simp)
    have tailLeaf : ∀ e ∈ tail, e.leaf = true := by
      intro e member
      exact leaf e (by simp [member])
    have first := granted_store_retirement entry outside live fetched headLeaf head
    have remaining := ih tailLeaf tailGrant
    simpa [List.length_cons, Nat.add_comm] using first.append remaining

theorem granted_entry_replay {g : Grants} {initial current final : Cpu} {a stop : Val}
    {events : List Discv5.EntrySet.X86_64.Event} (entry : Entry g initial)
    (outside : PeerOutside initial a)
    (run : Discv5.EntrySet.X86_64.Replay (entrySetTarget initial.rip) stop current events final)
    (clear : current.flags.df = false)
    (granted : AllGranted g initial (events.map Event.entrySet)) :
    PeerSafeRun initial.rip (continuation initial) a current events.length final := by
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
    have first := granted_entry_retirement entry outside live fetched head
    have remaining := ih nextClear tailGrant
    simpa [List.length_cons, Nat.add_comm] using first.append remaining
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
    have first := granted_copy_retires entry outside childRun clear copiedGrant
    have remaining := ih nextClear tailGrant
    simpa [List.length_append,List.length_map] using first.append remaining

theorem granted_replay {g : Grants} {initial current final : Cpu} {a : Val}
    {events : List Event} (entry : Entry g initial) (outside : PeerOutside initial a)
    (run : Replay g initial.rip (continuation initial) current events final)
    (clear : current.flags.df = false) (granted : AllGranted g initial events) :
    PeerSafeRun initial.rip (continuation initial) a current events.length final := by
  induction run with
  | done => exact .done _
  | @next state final tail i live away pc fetched rest ih =>
    have head : EventGranted g initial (.caller (observe state (instructionAt i))) := granted _ (by simp)
    have tailGrant : AllGranted g initial tail := by
      intro e member
      exact granted e (by simp [member])
    have nextClear : (step (instructionAt i) state).flags.df = false := by
      exact ((Discv5.EntrySet.X86_64.endpoint_step_ambient state _ (wrapper_ordinary i)).2.2.1).trans clear
    have first := granted_wrapper_retirement outside away live fetched head
    have remaining := ih nextClear tailGrant
    simpa [List.length_cons, Nat.add_comm] using first.append remaining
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
    have first := granted_entry_replay entry outside childRun clear childGrant
    have remaining := ih nextClear tailGrant
    simpa [List.length_append,List.length_map] using first.append remaining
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
    have first := granted_store_retires entry outside native.retires leaf childGrant
    have remaining := ih nextClear tailGrant
    simpa [List.length_append,List.length_map] using first.append remaining

end Discv5.SetEndpoint.X86_64
