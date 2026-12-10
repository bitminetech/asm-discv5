import Models.Discv5SetEndpointX86_64Public
import Proofs.Discv5SetEndpointX86_64PeerNative

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192

theorem EventGranted.read_away {g : Grants} {initial : Cpu} {a : Val} {event : Event}
    (granted : EventGranted g initial event) (outside : PeerOutside initial a) :
    ∀ p n, (eventAccess event).read = some (p,n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a := by
  intro p n read
  obtain ⟨region,member,inside⟩ := granted.2.1 p n read
  exact outside_read_away outside member (fun k fit => (inside k fit).1)

theorem EventGranted.write_away {g : Grants} {initial : Cpu} {a : Val} {event : Event}
    (granted : EventGranted g initial event) (outside : PeerOutside initial a) :
    ∀ p n, (eventAccess event).write = some (p,n) → ∀ k < n, a ≠ p + BitVec.ofNat 64 k := by
  intro p n write
  obtain ⟨region,member,inside⟩ := granted.2.2 p n write
  exact outside_write_away outside member (fun k fit => (inside k fit).1)

def RegionCovered (r : Region) (parents : List Region) : Prop :=
  ∃ parent ∈ parents, ∀ a, r.Contains a → parent.Contains a

def ChildLoansCovered (initial child : Cpu) : Prop :=
  (∀ r ∈ Discv5.EntrySet.X86_64.codeRegions child, RegionCovered r (codeRegions initial)) ∧
  (∀ r ∈ Discv5.EntrySet.X86_64.readRegions child, RegionCovered r (readRegions initial)) ∧
  (∀ r ∈ Discv5.EntrySet.X86_64.writeRegions child, RegionCovered r (writeRegions initial))

theorem child_event_granted {g : Grants} {initial child : Cpu} {event : Discv5.EntrySet.X86_64.Event}
    (scope : ChildLoansCovered initial child) (granted : Discv5.EntrySet.X86_64.Granted g child event) :
    EventGranted g initial (.entrySet event) := by
  cases event with
  | caller e =>
    obtain ⟨code,codeMember,codeSubset⟩ := scope.1 (Discv5.EntrySet.X86_64.callerCode child) (by simp [Discv5.EntrySet.X86_64.codeRegions])
    refine ⟨⟨code,codeMember,fun k fit => ?_⟩, ?_, ?_⟩
    · obtain ⟨hit,canonical,exec⟩ := granted.1 k fit
      exact ⟨codeSubset _ hit,canonical,exec⟩
    · intro p n read
      obtain ⟨region,member,inside⟩ := granted.2.1 p n read
      obtain ⟨parent,parentMember,subset⟩ := scope.2.1 region member
      exact ⟨parent,parentMember,fun k fit => ⟨subset _ (inside k fit).1,(inside k fit).2⟩⟩
    · intro p n write
      obtain ⟨region,member,inside⟩ := granted.2.2 p n write
      obtain ⟨parent,parentMember,subset⟩ := scope.2.2 region member
      exact ⟨parent,parentMember,fun k fit => ⟨subset _ (inside k fit).1,(inside k fit).2⟩⟩
  | copy e =>
    obtain ⟨code,codeMember,codeSubset⟩ := scope.1 (Discv5.EntrySet.X86_64.copyCode child) (by simp [Discv5.EntrySet.X86_64.codeRegions])
    refine ⟨⟨code,codeMember,fun k fit => ?_⟩, ?_, ?_⟩
    · obtain ⟨hit,canonical,exec⟩ := granted.1 k fit
      exact ⟨codeSubset _ hit,canonical,exec⟩
    · intro p n read
      obtain ⟨region,member,inside⟩ := granted.2.1 p n read
      obtain ⟨parent,parentMember,subset⟩ := scope.2.1 region member
      exact ⟨parent,parentMember,fun k fit => ⟨subset _ (inside k fit).1,(inside k fit).2⟩⟩
    · intro p n write
      cases h : e.write with
      | none => simp [eventAccess,h] at write
      | some q =>
        have eq : (q,1) = (p,n) := by simpa [eventAccess,h] using write
        cases eq
        obtain ⟨region,member,hit,canonical,writable⟩ := granted.2.2 p h
        obtain ⟨parent,parentMember,subset⟩ := scope.2.2 region member
        refine ⟨parent,parentMember,?_⟩
        intro k fit
        have zero : k = 0 := by omega
        subst k
        simpa using And.intro (subset p hit) (And.intro canonical writable)

theorem child_loans_covered {g : Grants} {initial child : Cpu} (entry : Entry g initial)
    (pc : child.rip = entrySetTarget initial.rip) (sp : child.regs.rsp = initial.regs.rsp-80#64)
    (tableEq : Discv5.EntrySet.X86_64.table child = table initial)
    (key : RegionCovered (Discv5.EntrySet.X86_64.keyLoan child) (readRegions initial))
    (value : RegionCovered (Discv5.EntrySet.X86_64.valueLoan child) (readRegions initial)) :
    ChildLoansCovered initial child := by
  have code1 : Discv5.EntrySet.X86_64.callerCode child = entryCode initial := by
    simp [Discv5.EntrySet.X86_64.callerCode,entryCode,pc]
  have code2 : Discv5.EntrySet.X86_64.copyCode child = copyCode initial := by
    simp [Discv5.EntrySet.X86_64.copyCode,copyCode,pc]
  have tableRead : RegionCovered (Discv5.EntrySet.X86_64.table child) (readRegions initial) := by
    rw [tableEq]
    exact ⟨table initial,by simp [readRegions],fun _ hit => hit⟩
  have tableWrite : RegionCovered (Discv5.EntrySet.X86_64.table child) (writeRegions initial) := by
    rw [tableEq]
    exact ⟨table initial,by simp [writeRegions],fun _ hit => hit⟩
  have stackRead : RegionCovered (Discv5.EntrySet.X86_64.stack child) (readRegions initial) :=
    ⟨stack initial,by simp [readRegions],child_stack_subset sp⟩
  have stackWrite : RegionCovered (Discv5.EntrySet.X86_64.stack child) (writeRegions initial) :=
    ⟨stack initial,by simp [writeRegions],child_stack_subset sp⟩
  have returnRead : RegionCovered (Discv5.EntrySet.X86_64.returnSlot child) (readRegions initial) :=
    ⟨stack initial,by simp [readRegions],child_return_subset entry sp⟩
  constructor
  · intro r mem
    simp only [Discv5.EntrySet.X86_64.codeRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · rw [code1]; exact ⟨entryCode initial,by simp [codeRegions],fun _ hit => hit⟩
    · rw [code2]; exact ⟨copyCode initial,by simp [codeRegions],fun _ hit => hit⟩
  constructor
  · intro r mem
    simp only [Discv5.EntrySet.X86_64.readRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact stackRead
    · exact returnRead
    · exact tableRead
    · exact key
    · exact value
  · intro r mem
    simp only [Discv5.EntrySet.X86_64.writeRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact stackWrite
    · exact tableWrite

theorem ip4_child_loans_covered {g : Grants} {initial before : Cpu} (entry : Entry g initial)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (state : before.regs.rbx = initial.regs.rdi) (endpoint : before.regs.rbp = initial.regs.rsi) :
    ChildLoansCovered initial (linked (ip4Setup initial before) initial.rip 18 (entrySetTarget initial.rip)) := by
  let child := linked (ip4Setup initial before) initial.rip 18 (entrySetTarget initial.rip)
  have regions := ip4_linked_regions initial before state endpoint
  have childSP : child.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [child,linked,ip4Setup,movePC,Regs.set,sp]
    bv_decide
  apply child_loans_covered entry (by rfl) childSP regions.1
  · rw [regions.2.1]
    exact ⟨literalRegion initial.rip expectedIP,by simp [readRegions,literals,literalBindings],fun _ h => h⟩
  · rw [regions.2.2]
    exact ⟨endpointRegion initial,by simp [readRegions],endpoint_value_subset entry (by decide)⟩

theorem ip6_child_loans_covered {g : Grants} {initial before : Cpu} (entry : Entry g initial)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (state : before.regs.rbx = initial.regs.rdi) (endpoint : before.regs.rbp = initial.regs.rsi) :
    ChildLoansCovered initial (linked (ip6Setup initial before) initial.rip 30 (entrySetTarget initial.rip)) := by
  let child := linked (ip6Setup initial before) initial.rip 30 (entrySetTarget initial.rip)
  have regions := ip6_linked_regions initial before state endpoint
  have childSP : child.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [child,linked,ip6Setup,movePC,Regs.set,sp]
    bv_decide
  apply child_loans_covered entry (by rfl) childSP regions.1
  · rw [regions.2.1]
    exact ⟨literalRegion initial.rip expectedIP6,by simp [readRegions,literals,literalBindings],fun _ h => h⟩
  · rw [regions.2.2]
    exact ⟨endpointRegion initial,by simp [readRegions],endpoint_value_subset entry (by decide)⟩

theorem udp_child_loans_covered {g : Grants} {initial before : Cpu} (entry : Entry g initial)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (state : before.regs.rbx = initial.regs.rdi)
    {datum : Int × List UInt8} (member : datum ∈ literalBindings)
    (key : before.regs.r12 = (literalRegion initial.rip datum).base)
    (keyLen : before.regs.r13.toNat = datum.2.length) (width : before.regs.r14.toNat ≤ 8) :
    ChildLoansCovered initial (linked (secondSetup initial before) initial.rip 49 (entrySetTarget initial.rip)) := by
  let child := linked (secondSetup initial before) initial.rip 49 (entrySetTarget initial.rip)
  have regions := second_linked_regions initial before state sp key keyLen
  have childSP : child.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [child,linked,secondSetup,movePC,Regs.set,sp]
    bv_decide
  apply child_loans_covered entry (by rfl) childSP regions.1
  · rw [regions.2.1]
    refine ⟨literalRegion initial.rip datum,?_,fun _ h => h⟩
    simp only [readRegions,List.mem_append]
    right
    exact List.mem_map.mpr ⟨datum,member,rfl⟩
  · rw [regions.2.2]
    exact ⟨stack initial,by simp [readRegions],port_value_subset entry width⟩

/-- Every child retirement inherits the parent grant at the actual linked site. -/
theorem child_completed_granted {g : Grants} {initial child finish : Cpu}
    {events : List Discv5.EntrySet.X86_64.Event}
    (scope : ChildLoansCovered initial child) (ready : Discv5.EntrySet.X86_64.Entry g child)
    (done : Discv5.EntrySet.X86_64.Completed child finish events) :
    ∀ event ∈ events, EventGranted g initial (.entrySet event) := by
  intro event member
  exact child_event_granted scope (_root_.X86_64.discv5_entry_set.equal.memorySafety g child finish events ready done event member)

theorem store_completed_granted {g : Grants} {initial child finish : Cpu}
    {events : List Discv5.StoreBE.X86_64.Observation}
    (entry : Entry g initial) (sp : child.regs.rsp = initial.regs.rsp-80#64)
    (output : RegionCovered (Discv5.StoreBE.X86_64.output child) (writeRegions initial))
    (ready : Discv5.StoreBE.X86_64.Entry (storeBETarget initial.rip) child)
    (done : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip) child finish events) :
    ∀ event ∈ events, EventGranted g initial (.storeBE event) := by
  have safe := _root_.X86_64.discv5_store_be.equal.memorySafety (storeBETarget initial.rip) child finish events ready done
  intro event member
  refine ⟨⟨storeCode initial,by simp [codeRegions],?_⟩,?_,?_⟩
  · intro k fit
    have hit := (safe.1 event member).2 k fit
    have inside : (storeCode initial).Contains (event.fetch + BitVec.ofNat 64 k) := by
      simpa [Discv5.StoreBE.X86_64.codeRegion,storeCode,Discv5.StoreBE.X86_64.imageBytes,
        Discv5.StoreBE.Image.x86_64] using hit
    have permit := entry.textGranted (storeCode initial) (by simp [codeRegions]) _ inside
    exact ⟨inside,permit.2,permit.1⟩
  · intro p n read
    have present : (p,n) ∈ events.filterMap Discv5.StoreBE.X86_64.Observation.read :=
      List.mem_filterMap.mpr ⟨event,member,read⟩
    rw [safe.2.1] at present
    have pair : (p,n) = (child.regs.rsp,8) := by simpa using present
    cases pair
    refine ⟨stack initial,by simp [readRegions],?_⟩
    intro k fit
    have hit : (Discv5.EntrySet.X86_64.returnSlot child).Contains (child.regs.rsp + BitVec.ofNat 64 k) := by
      apply Discv5.Bucket.X86_64.offset_in
      · exact child_return_valid entry sp
      · exact fit
    have inside := child_return_subset entry sp _ hit
    exact ⟨inside,entry.readCanonical _ (by simp [readRegions]) _ inside,
      entry.readGranted _ (by simp [readRegions]) _ inside⟩
  · intro p n write
    cases h : event.write with
    | none => simp [eventAccess,h] at write
    | some q =>
      have eq : (q,1) = (p,n) := by simpa [eventAccess,h] using write
      cases eq
      have present : p ∈ events.filterMap Discv5.StoreBE.X86_64.Observation.write :=
        List.mem_filterMap.mpr ⟨event,member,h⟩
      have hit := safe.2.2.1 p present
      obtain ⟨region,regionMember,subset⟩ := output
      have inside := subset p hit
      refine ⟨region,regionMember,?_⟩
      intro k fit
      have zero : k = 0 := by omega
      subst k
      have readable : region ∈ readRegions initial := by
        simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at regionMember
        rcases regionMember with rfl | rfl <;> simp [readRegions]
      simpa using And.intro inside (And.intro (entry.readCanonical region readable p inside)
        (entry.writeGranted region regionMember p inside))

theorem linked_store_events_granted {g : Grants} {initial before finish : Cpu}
    {events : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 before) (frame : PostFrame initial before.mem)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (width : before.regs.r14.toNat ≤ 8)
    (done : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial before) initial.rip 43 (storeBETarget initial.rip)) finish events) :
    ∀ event ∈ events, EventGranted g initial (.storeBE event) := by
  let child := linked (storeSetup initial before) initial.rip 43 (storeBETarget initial.rip)
  have childSP : child.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [child,linked,storeSetup,movePC,Regs.set,sp]
    bv_decide
  have ptr : child.regs.rdi = initial.regs.rsp-72#64 := by simp [child,linked,storeSetup,movePC,Regs.set,sp]
  have childWidth : child.regs.rdx.toNat ≤ 8 := by simpa [child,linked,storeSetup,movePC,Regs.set] using width
  have output : RegionCovered (Discv5.StoreBE.X86_64.output child) (writeRegions initial) := by
    rw [store_output_piece childSP ptr]
    exact ⟨stack initial,by simp [writeRegions],port_value_subset entry childWidth⟩
  exact store_completed_granted entry childSP output (linked_store_ready entry cursor frame sp width) done

theorem AllGranted.append {g : Grants} {initial : Cpu} {a b : List Event}
    (left : AllGranted g initial a) (right : AllGranted g initial b) : AllGranted g initial (a ++ b) := by
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact left event h
  · exact right event h

theorem wrapper_code_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) (i : Site) :
    ∀ k < (instructionAt i).len,
      (callerCode initial).Contains (sitePC initial.rip i + BitVec.ofNat 64 k) ∧
      canonical (sitePC initial.rip i + BitVec.ofNat 64 k) = true ∧
      g.executable (sitePC initial.rip i + BitVec.ofNat 64 k) := by
  intro k fit
  have range : offsets[i.val]! + (instructionAt i).len ≤ Image.x86_64.length :=
    (show ∀ j : Site, offsets[j.val]! + (instructionAt j).len ≤ Image.x86_64.length from by decide +kernel) i
  have hit := Discv5.Bucket.X86_64.offset_in (entry.textValid (callerCode initial) (by simp [codeRegions]))
    (i:=offsets[i.val]!+k) (by change offsets[i.val]!+k < Image.x86_64.length; omega)
  have inside : (callerCode initial).Contains (sitePC initial.rip i + BitVec.ofNat 64 k) := by
    simpa only [sitePC, BitVec.ofNat_add, ← BitVec.add_assoc] using hit
  have permit := entry.textGranted (callerCode initial) (by simp [codeRegions]) _ inside
  exact ⟨inside,permit.2,permit.1⟩

theorem marked_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) (i : Site) :
    EventGranted g initial (marked initial.rip i) := by
  refine ⟨⟨callerCode initial,by simp [codeRegions],wrapper_code_granted entry i⟩,?_,?_⟩
  · intro p n h; cases h
  · intro p n h; cases h

theorem marked_list_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) (sites : List Site) :
    AllGranted g initial (sites.map (marked initial.rip)) := by
  intro event member
  obtain ⟨site,_,rfl⟩ := List.mem_map.mp member
  exact marked_granted entry site

theorem wrapper_read_granted {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (i : Site) (p : Val) (n : Nat) (region : Region) (member : region ∈ readRegions initial)
    (inside : ∀ k < n, region.Contains (p + BitVec.ofNat 64 k)) :
    EventGranted g initial (.caller ⟨sitePC initial.rip i,(instructionAt i).len,some (p,n),none⟩) := by
  refine ⟨⟨callerCode initial,by simp [codeRegions],wrapper_code_granted entry i⟩,?_,?_⟩
  · intro q m equal
    have pair : (p,n) = (q,m) := Option.some.inj equal
    cases pair
    exact ⟨region,member,fun k fit => ⟨inside k fit,entry.readCanonical region member _ (inside k fit),
      entry.readGranted region member _ (inside k fit)⟩⟩
  · intro q m equal; cases equal

theorem wrapper_write_granted {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (i : Site) (p : Val) (n : Nat) (region : Region) (member : region ∈ writeRegions initial)
    (inside : ∀ k < n, region.Contains (p + BitVec.ofNat 64 k)) :
    EventGranted g initial (.caller ⟨sitePC initial.rip i,(instructionAt i).len,none,some (p,n)⟩) := by
  have readable : region ∈ readRegions initial := by
    simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> simp [readRegions]
  refine ⟨⟨callerCode initial,by simp [codeRegions],wrapper_code_granted entry i⟩,?_,?_⟩
  · intro q m equal; cases equal
  · intro q m equal
    have pair : (p,n) = (q,m) := Option.some.inj equal
    cases pair
    exact ⟨region,member,fun k fit => ⟨inside k fit,entry.readCanonical region readable _ (inside k fit),
      entry.writeGranted region member _ (inside k fit)⟩⟩

theorem save_trace_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) {n : Nat} (bound : n ≤ 6) :
    AllGranted g initial (saveTrace initial n) := by
  intro event member
  obtain ⟨j,jmem,rfl⟩ := List.mem_map.mp member
  have fit : j < 6 := by have := List.mem_range.mp jmem; omega
  let site : Site := ⟨j,by omega⟩
  have granted := wrapper_write_granted entry site (saveAddress initial j) 8 (stack initial)
    (by simp [writeRegions]) (fun k h => sp_saved entry fit h)
  simpa [site,sitePC,instructionAt] using granted

theorem prologue_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    AllGranted g initial (prologueEvents initial) := by
  apply AllGranted.append (save_trace_granted entry (by decide))
  intro event member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> exact marked_granted entry _

theorem restore_event_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) {n : Nat} (fit : n < 6) :
    EventGranted g initial (restoreEvent initial n) := by
  have slot : restoreAddress initial n = saveAddress initial (5-n) := by
    unfold restoreAddress saveAddress
    congr 2
    omega
  apply wrapper_read_granted entry (restoreSite n) _ 8 (stack initial) (by simp [readRegions])
  intro k bound
  rw [slot]
  exact sp_saved entry (by omega) bound

theorem restore_trace_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) {n : Nat} (bound : n ≤ 6) :
    AllGranted g initial (restoreTrace initial n) := by
  induction n with
  | zero => intro event member; cases member
  | succ n ih =>
    apply AllGranted.append (ih (by omega))
    intro event member
    simp only [List.mem_singleton] at member
    subst event
    exact restore_event_granted entry (by omega)

theorem finish_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    AllGranted g initial (finishTrace initial) := by
  have head : AllGranted g initial ([marked initial.rip 52] ++ restoreTrace initial 6) := by
    apply AllGranted.append
    · intro event member
      simp only [List.mem_singleton] at member
      subst event
      exact marked_granted entry 52
    · exact restore_trace_granted entry (by decide)
  apply AllGranted.append head
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  have granted := wrapper_read_granted entry 59 initial.regs.rsp 8 (returnSlot initial)
    (by simp [readRegions]) (fun k fit => Discv5.Bucket.X86_64.offset_in
      (entry.readValid _ (by simp [readRegions])) fit)
  exact granted

theorem call_event_granted {g : Grants} {initial before : Cpu} (entry : Entry g initial)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) {i : Site}
    (call : i = 18 ∨ i = 30 ∨ i = 43 ∨ i = 49) :
    EventGranted g initial (.caller ⟨sitePC initial.rip i,5,none,some (before.regs.rsp-8#64,8)⟩) := by
  have length : (instructionAt i).len = 5 := by
    rcases call with rfl | rfl | rfl | rfl <;> rfl
  have granted := wrapper_write_granted entry i (before.regs.rsp-8#64) 8 (stack initial)
    (by simp [writeRegions]) (fun k fit => call_slot_in_stack entry sp k fit)
  simpa [length] using granted

theorem endpoint_word_granted {g : Grants} {initial : Cpu} (entry : Entry g initial)
    {i : Site} (site : i = 10 ∨ i = 34) {off : Nat} (valid : off = 0 ∨ off = 8) :
    EventGranted g initial (.caller ⟨sitePC initial.rip i,4,
      some ((endpointRegion initial).base + BitVec.ofNat 64 off,8),none⟩) := by
  have length : (instructionAt i).len = 4 := by rcases site with rfl | rfl <;> rfl
  have within : ∀ k < 8, (endpointRegion initial).Contains
      ((endpointRegion initial).base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
    intro k fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply Discv5.Bucket.X86_64.offset_in (entry.readValid (endpointRegion initial) (by simp [readRegions]))
    rcases valid with rfl | rfl <;> change _ < 32 <;> omega
  have granted := wrapper_read_granted entry i _ 8 (endpointRegion initial) (by simp [readRegions]) within
  simpa [length] using granted

theorem map_child_granted {g : Grants} {initial child finish : Cpu}
    {events : List Discv5.EntrySet.X86_64.Event} (scope : ChildLoansCovered initial child)
    (ready : Discv5.EntrySet.X86_64.Entry g child) (done : Discv5.EntrySet.X86_64.Completed child finish events) :
    AllGranted g initial (events.map Event.entrySet) := by
  intro event member
  obtain ⟨childEvent,inside,rfl⟩ := List.mem_map.mp member
  exact child_completed_granted scope ready done childEvent inside

theorem ip4_call_trace_granted {g : Grants} {initial before finish : Cpu}
    {events : List Discv5.EntrySet.X86_64.Event} (entry : Entry g initial)
    (cursor : Cursor initial.rip 13 before) (frame : StackFrame initial before.mem)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (state : before.regs.rbx = initial.regs.rdi) (endpoint : before.regs.rbp = initial.regs.rsi)
    (direction : before.flags.df = false)
    (done : Discv5.EntrySet.X86_64.Completed
      (linked (ip4Setup initial before) initial.rip 18 (entrySetTarget initial.rip)) finish events) :
    AllGranted g initial ([13,14,15,16,17].map (marked initial.rip) ++
      [.caller ⟨sitePC initial.rip 18,5,none,some (before.regs.rsp-8#64,8)⟩] ++ events.map Event.entrySet) := by
  apply AllGranted.append
  · exact AllGranted.append (marked_list_granted entry _) (by
      intro e h
      simp only [List.mem_singleton] at h
      subst e
      exact call_event_granted entry sp (by simp))
  · exact map_child_granted (ip4_child_loans_covered entry sp state endpoint)
      (ip4_first_child_ready entry cursor frame sp state endpoint direction) done

theorem ip6_call_trace_granted {g : Grants} {initial before finish : Cpu}
    {events : List Discv5.EntrySet.X86_64.Event} (entry : Entry g initial)
    (cursor : Cursor initial.rip 25 before) (frame : StackFrame initial before.mem)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (state : before.regs.rbx = initial.regs.rdi) (endpoint : before.regs.rbp = initial.regs.rsi)
    (direction : before.flags.df = false)
    (done : Discv5.EntrySet.X86_64.Completed
      (linked (ip6Setup initial before) initial.rip 30 (entrySetTarget initial.rip)) finish events) :
    AllGranted g initial ([25,26,27,28,29].map (marked initial.rip) ++
      [.caller ⟨sitePC initial.rip 30,5,none,some (before.regs.rsp-8#64,8)⟩] ++ events.map Event.entrySet) := by
  apply AllGranted.append
  · exact AllGranted.append (marked_list_granted entry _) (by
      intro e h
      simp only [List.mem_singleton] at h
      subst e
      exact call_event_granted entry sp (by simp))
  · exact map_child_granted (ip6_child_loans_covered entry sp state endpoint)
      (ip6_first_child_ready entry cursor frame sp state endpoint direction) done

theorem udp_call_trace_granted {g : Grants} {initial before finish : Cpu}
    {events : List Discv5.EntrySet.X86_64.Event} (entry : Entry g initial)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (state : before.regs.rbx = initial.regs.rdi)
    {datum : Int × List UInt8} (member : datum ∈ literalBindings)
    (key : before.regs.r12 = (literalRegion initial.rip datum).base)
    (keyLen : before.regs.r13.toNat = datum.2.length) (width : before.regs.r14.toNat ≤ 8)
    (ready : Discv5.EntrySet.X86_64.Entry g
      (linked (secondSetup initial before) initial.rip 49 (entrySetTarget initial.rip)))
    (done : Discv5.EntrySet.X86_64.Completed
      (linked (secondSetup initial before) initial.rip 49 (entrySetTarget initial.rip)) finish events) :
    AllGranted g initial ([44,45,46,47,48].map (marked initial.rip) ++
      [.caller ⟨sitePC initial.rip 49,5,none,some (before.regs.rsp-8#64,8)⟩] ++ events.map Event.entrySet) := by
  apply AllGranted.append
  · exact AllGranted.append (marked_list_granted entry _) (by
      intro e h
      simp only [List.mem_singleton] at h
      subst e
      exact call_event_granted entry sp (by simp))
  · exact map_child_granted (udp_child_loans_covered entry sp state member key keyLen width) ready done

theorem store_call_trace_granted {g : Grants} {initial before finish : Cpu}
    {events : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 before) (frame : PostFrame initial before.mem)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (width : before.regs.r14.toNat ≤ 8)
    (done : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial before) initial.rip 43 (storeBETarget initial.rip)) finish events) :
    AllGranted g initial ([41,42].map (marked initial.rip) ++
      [.caller ⟨sitePC initial.rip 43,5,none,some (before.regs.rsp-8#64,8)⟩] ++ events.map Event.storeBE) := by
  apply AllGranted.append
  · exact AllGranted.append (marked_list_granted entry _) (by
      intro e h
      simp only [List.mem_singleton] at h
      subst e
      exact call_event_granted entry sp (by simp))
  · intro e member
    obtain ⟨childEvent,inside,rfl⟩ := List.mem_map.mp member
    exact linked_store_events_granted entry cursor frame sp width done childEvent inside

theorem wrapper_safe_of_grant {g : Grants} {initial current : Cpu} {a : Val} {i : Instr}
    (outside : PeerOutside initial a) (fetched : fetch initial.rip current = some i)
    (granted : EventGranted g initial (.caller (observe current i)))
    :
    PeerSafe initial.rip current a i := by
  apply PeerSafe.wrapper fetched
  · exact granted.read_away outside
  · exact granted.write_away outside

theorem entry_safe_of_grant {g : Grants} {initial current : Cpu} {a : Val} {i : Instr}
    (outside : PeerOutside initial a)
    (fetched : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) current = some i)
    (granted : EventGranted g initial (.entrySet (.caller (Discv5.EntrySet.X86_64.observe current i))))
    :
    PeerSafe initial.rip current a i := by
  apply PeerSafe.entry fetched
  · exact granted.read_away outside
  · exact granted.write_away outside

theorem copy_safe_of_grant {g : Grants} {initial current : Cpu} {a : Val} {i : Instr}
    (outside : PeerOutside initial a)
    (fetched : Discv5.Copy.X86_64.fetch (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip)) current = some i)
    (direction : current.flags.df = false)
    (granted : EventGranted g initial (.entrySet (.copy (Discv5.Copy.X86_64.observe current i)))) :
    PeerSafe initial.rip current a i := by
  apply PeerSafe.copy fetched direction
  · exact granted.read_away outside
  · intro p write
    have w : (eventAccess (.entrySet (.copy (Discv5.Copy.X86_64.observe current i)))).write = some (p,1) := by
      simp [eventAccess,write]
    have away := granted.write_away outside p 1 w 0 (by decide)
    simpa using away

theorem store_safe_of_grant {g : Grants} {initial current : Cpu} {a : Val} {i : Instr}
    (outside : PeerOutside initial a) (fetched : Discv5.StoreBE.X86_64.fetch (storeBETarget initial.rip) current = some i)
    (leaf : (Discv5.StoreBE.X86_64.observe current i).leaf = true)
    (granted : EventGranted g initial (.storeBE (Discv5.StoreBE.X86_64.observe current i))) :
    PeerSafe initial.rip current a i := by
  apply PeerSafe.store fetched leaf
  · exact granted.read_away outside
  · intro p write
    have w : (eventAccess (.storeBE (Discv5.StoreBE.X86_64.observe current i))).write = some (p,1) := by
      simp [eventAccess,write]
    have away := granted.write_away outside p 1 w 0 (by decide)
    simpa using away

end Discv5.SetEndpoint.X86_64
