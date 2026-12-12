import Reference.Discv5ShellCloseLinux

namespace Discv5.ShellClose.Windows

open Discv5.ShellClose.Linux (Word Socket DescriptorTable closed release replace)

inductive Lifecycle where
  | released
  | started
  | socketUnknown
  | startupUnknown
  deriving DecidableEq, Repr

def Lifecycle.encoding : Lifecycle → Word
  | .released => 0
  | .started => 1
  | .socketUnknown => 2
  | .startupUnknown => 3

structure Context where
  slot : Word
  life : Lifecycle
  deriving DecidableEq, Repr

def Context.Valid (c : Context) : Prop :=
  match c.life with
  | .released | .startupUnknown => c.slot = closed
  | .started => True
  | .socketUnknown => c.slot ≠ closed

def Context.reusable (c : Context) : Prop :=
  c.life = .released ∧ c.slot = closed

inductive Request where
  | closeSocket (handle : Word)
  | cleanup
  deriving DecidableEq, Repr

/-- Success confirms release. On failure the resource may have been released
and Winsock can change the thread's last error. The caller has only the native
return value and retains the ownership record on failure. -/
inductive Completion where
  | ok
  | error (lastError : BitVec 32) (freed : Bool)
  deriving DecidableEq, Repr

def Completion.result : Completion → BitVec 32
  | .ok => 0
  | .error .. => -1

def Completion.released : Completion → Bool
  | .ok => true
  | .error _ freed => freed

structure Result where
  context : Context
  status : Word := 0
  deriving DecidableEq, Repr

inductive Step where
  | done (result : Result)
  | issue (request : Request) (next : Completion → Step)

def cleanup : Step :=
  .issue .cleanup fun
    | .ok => .done ⟨⟨closed, .released⟩, 0⟩
    | .error .. => .done ⟨⟨closed, .startupUnknown⟩, 0⟩

/-- A failed close retains the startup reference. Closing an unresolved
context again only republishes the existing state. -/
def reference (c : Context) : Step :=
  match c.life with
  | .released | .socketUnknown | .startupUnknown => .done ⟨c, 0⟩
  | .started =>
    if c.slot = closed then cleanup
    else .issue (.closeSocket c.slot) fun
      | .ok => cleanup
      | .error .. => .done ⟨⟨c.slot, .socketUnknown⟩, 0⟩

def cleanupOutcome (completion : Completion) : Lifecycle :=
  if completion.result = 0 then .released else .startupUnknown

def activeEffects (handle : Word) (close cleanupReply : Completion) : List (Request × Completion) :=
  [(.closeSocket handle, close)] ++ if close.result = 0 then [(.cleanup, cleanupReply)] else []

def activeOutcome (c : Context) (close cleanupReply : Completion) : Context :=
  if close.result = 0 then ⟨closed, cleanupOutcome cleanupReply⟩ else {c with life := .socketUnknown}

def expectedEffects (c : Context) (close cleanupReply : Completion) : List (Request × Completion) :=
  if c.life = .started then
    if c.slot = closed then [(.cleanup, cleanupReply)] else activeEffects c.slot close cleanupReply
  else []

def expectedContext (c : Context) (close cleanupReply : Completion) : Context :=
  if c.life = .started then
    if c.slot = closed then {c with life := cleanupOutcome cleanupReply}
    else activeOutcome c close cleanupReply
  else c

structure ResourceState where
  descriptors : DescriptorTable
  hasReference : Nat → Prop

def dispatchAllowed (owner : Nat) (socket : Option Socket) (r : ResourceState) : Request → Prop
  | .closeSocket handle => r.hasReference owner ∧
      ∃ h, socket = some h ∧ h.fd = handle ∧ r.descriptors h.fd = some h.identity
  | .cleanup => r.hasReference owner ∧
      ∀ h ∈ socket, r.descriptors h.fd ≠ some h.identity

/-- Live peer Winsock activity retains independent startup references. While a
peer is live, release of this context's reference is nonfinal. -/
def perform (owner : Nat) (socket : Option Socket)
    (r : ResourceState) (request : Request) (completion : Completion) : ResourceState :=
  if completion.released then
    match request with
    | .closeSocket _ =>
      { r with descriptors := socket.elim r.descriptors fun h =>
          if r.descriptors h.fd = some h.identity then release r.descriptors h else r.descriptors }
    | .cleanup => { r with hasReference := fun other => r.hasReference other ∧ other ≠ owner }
  else r

inductive Run (owner : Nat) (socket : Option Socket) :
    Step → ResourceState → List (Request × Completion) → Result → ResourceState → Prop
  | done (result : Result) (r : ResourceState) :
      Run owner socket (.done result) r [] result r
  | call (request : Request) (next : Completion → Step) (completion : Completion)
      (r r' : ResourceState) (rest : List (Request × Completion)) (result : Result)
      (permitted : dispatchAllowed owner socket r request)
      (remaining : Run owner socket (next completion)
        (perform owner socket r request completion) rest result r') :
      Run owner socket (.issue request next) r ((request, completion) :: rest) result r'

theorem unresolved_has_no_dispatch (c : Context)
    (h : c.life = .socketUnknown ∨ c.life = .startupUnknown) :
    reference c = .done ⟨c, 0⟩ ∧ ¬ c.reusable := by
  rcases h with h | h <;> simp [reference, Context.reusable, h]

theorem socket_failure_preserves_record (c : Context)
    (started : c.life = .started) (live : c.slot ≠ closed) (err : BitVec 32) (freed : Bool) :
    ∃ next, reference c = .issue (.closeSocket c.slot) next ∧
      next (.error err freed) = .done ⟨⟨c.slot, .socketUnknown⟩, 0⟩ := by
  simp [reference, started, live]

theorem cleanup_preserves_peers (owner other : Nat) (apart : other ≠ owner)
    (socket : Option Socket) (r : ResourceState) (completion : Completion) :
    (perform owner socket r .cleanup completion).hasReference other ↔ r.hasReference other := by
  unfold perform
  split <;> simp [apart]

theorem cleanup_preserves_descriptors (owner : Nat) (socket : Option Socket)
    (r : ResourceState) (completion : Completion) :
    (perform owner socket r .cleanup completion).descriptors = r.descriptors := by
  unfold perform
  split <;> rfl

theorem close_preserves_references (owner : Nat) (socket : Option Socket)
    (r : ResourceState) (handle : Word) (completion : Completion) :
    (perform owner socket r (.closeSocket handle) completion).hasReference = r.hasReference := by
  unfold perform
  split <;> rfl

theorem successful_close_releases_owned_socket (owner : Nat) (socket : Socket) (r : ResourceState)
    (held : r.descriptors socket.fd = some socket.identity) :
    (perform owner (some socket) r (.closeSocket socket.fd) .ok).descriptors socket.fd = none := by
  simp [perform, Completion.released, release, held]

theorem successful_close_cannot_remove_reused_handle (owner : Nat) (socket : Socket)
    (r : ResourceState) (notOwned : r.descriptors socket.fd ≠ some socket.identity) :
    (perform owner (some socket) r (.closeSocket socket.fd) .ok).descriptors = r.descriptors := by
  simp [perform, Completion.released, notOwned]

theorem close_preserves_other_descriptors (owner : Nat) (socket : Socket) (r : ResourceState)
    (address : Word) (apart : address ≠ socket.fd) (completion : Completion) :
    (perform owner (some socket) r (.closeSocket socket.fd) completion).descriptors address =
      r.descriptors address := by
  by_cases held : r.descriptors socket.fd = some socket.identity
  · cases completion with
    | ok => simp [perform, held, Completion.released, release, apart]
    | error _ freed => cases freed <;> simp [perform, held, Completion.released, release, apart]
  · cases completion <;> simp [perform, held, Completion.released]

theorem Run.preservesPeerReference {owner other : Nat} {socket : Option Socket}
    {step : Step} {r r' : ResourceState} {trace : List (Request × Completion)} {result : Result}
    (run : Run owner socket step r trace result r') (apart : other ≠ owner) :
    r'.hasReference other ↔ r.hasReference other := by
  induction run with
  | done => rfl
  | call request _ completion r _ _ _ _ _ ih =>
    apply ih.trans
    cases request with
    | cleanup => exact cleanup_preserves_peers owner other apart socket r completion
    | closeSocket handle =>
      rw [close_preserves_references owner socket r handle completion]

theorem Run.preservesPeerDescriptor {owner : Nat} {socket : Option Socket} {address : Word}
    {step : Step} {r r' : ResourceState} {trace : List (Request × Completion)} {result : Result}
    (run : Run owner socket step r trace result r') (apart : ∀ held ∈ socket, address ≠ held.fd) :
    r'.descriptors address = r.descriptors address := by
  induction run with
  | done => rfl
  | call request _ completion r _ _ _ permitted _ ih =>
    apply ih.trans
    cases request with
    | cleanup => rw [cleanup_preserves_descriptors owner socket r completion]
    | closeSocket handle =>
      obtain ⟨_, held, rfl, rfl, _⟩ := permitted
      exact close_preserves_other_descriptors owner held r address (apart held (by simp)) completion

def peerDescriptor (r : ResourceState) (address : Word) (value : Option Nat) : ResourceState :=
  {r with descriptors := replace r.descriptors address value}

def PeerMayReplace (socket : Option Socket) (r : ResourceState) (address : Word) (value : Option Nat) : Prop :=
  ∀ held ∈ socket, address = held.fd →
    r.descriptors held.fd ≠ some held.identity ∧ value ≠ some held.identity

theorem peerDispatch {owner : Nat} {socket : Option Socket} {r : ResourceState}
    {request : Request} {address : Word} {value : Option Nat}
    (peer : PeerMayReplace socket r address value)
    (granted : dispatchAllowed owner socket r request) :
    dispatchAllowed owner socket (peerDescriptor r address value) request := by
  cases request with
  | cleanup =>
    refine ⟨granted.1, fun h mem => ?_⟩
    by_cases same : address = h.fd
    · exact by simpa [peerDescriptor, replace, same] using (peer h mem same).2
    · exact by simpa [peerDescriptor, replace, Ne.symm same] using granted.2 h mem
  | closeSocket handle =>
    obtain ⟨ref, held, mem, fd, own⟩ := granted
    have apart : address ≠ held.fd := fun same => (peer held (by simp [mem]) same).1 own
    exact ⟨ref, held, mem, fd, by simpa [peerDescriptor, replace, Ne.symm apart] using own⟩

theorem performPeerCommutes {owner : Nat} {socket : Option Socket} {r : ResourceState}
    {request : Request} {reply : Completion} {address : Word} {value : Option Nat}
    (peer : PeerMayReplace socket r address value) :
    perform owner socket (peerDescriptor r address value) request reply =
      peerDescriptor (perform owner socket r request reply) address value := by
  unfold perform
  split
  · cases request with
    | cleanup => rfl
    | closeSocket _ =>
      cases socket with
      | none => rfl
      | some held =>
        by_cases own : r.descriptors held.fd = some held.identity
        · have apart : address ≠ held.fd := fun same => (peer held (by simp) same).1 own
          have same : (peerDescriptor r address value).descriptors held.fd = some held.identity := by
            simpa [peerDescriptor, replace, Ne.symm apart] using own
          simp only [Option.elim, same, own, if_pos]
          change ({r with descriptors := release (replace r.descriptors address value) held} : ResourceState) =
            ({r with descriptors := replace (release r.descriptors held) address value} : ResourceState)
          congr 1
          funext point
          by_cases here : point = held.fd
          · subst point
            simp [release, replace, Ne.symm apart]
          · simp [release, replace, here]
        · have same : (peerDescriptor r address value).descriptors held.fd ≠ some held.identity := by
            by_cases here : address = held.fd
            · simpa [peerDescriptor, replace, here] using (peer held (by simp) here).2
            · simpa [peerDescriptor, replace, Ne.symm here] using own
          change replace r.descriptors address value held.fd ≠ some held.identity at same
          simp [peerDescriptor, same, own]
  · rfl

theorem performPermitsPeer {owner : Nat} {socket : Option Socket} {r : ResourceState}
    {request : Request} {reply : Completion} {address : Word} {value : Option Nat}
    (peer : PeerMayReplace socket r address value) :
    PeerMayReplace socket (perform owner socket r request reply) address value := by
  intro held mem same
  have allowed := peer held mem same
  refine ⟨?_, allowed.2⟩
  unfold perform
  split
  · cases request with
    | cleanup => exact allowed.1
    | closeSocket _ =>
      have heldEq : socket = some held := by simpa using mem
      simp [heldEq, allowed.1]
  · exact allowed.1

theorem Run.peerReplace {owner : Nat} {socket : Option Socket}
    {step : Step} {r r' : ResourceState} {trace : List (Request × Completion)} {result : Result}
    (run : Run owner socket step r trace result r') {address : Word} {value : Option Nat}
    (peer : PeerMayReplace socket r address value) :
    Run owner socket step (peerDescriptor r address value) trace result (peerDescriptor r' address value) := by
  induction run with
  | done => exact .done _ _
  | call request next completion r _ _ _ granted _ ih =>
    apply Run.call
    · exact peerDispatch peer granted
    · rw [performPeerCommutes peer]
      exact ih (performPermitsPeer peer)

theorem successful_cleanup_releases_owned_reference (owner : Nat) (socket : Option Socket)
    (r : ResourceState) : ¬ (perform owner socket r .cleanup .ok).hasReference owner := by
  simp [perform, Completion.released]

theorem cleanup_result (owner : Nat) (socket : Option Socket)
    {r r' : ResourceState} {trace : List (Request × Completion)} {result : Result}
    (run : Run owner socket cleanup r trace result r') :
    ∃ completion, trace = [(.cleanup, completion)] ∧
      result.context = ⟨closed, if completion.result = 0 then .released else .startupUnknown⟩ ∧
      result.status = 0 ∧ r' = perform owner socket r .cleanup completion := by
  change Run owner socket (.issue .cleanup _) r trace result r' at run
  cases run with
  | call _ _ completion _ _ _ _ _ remaining =>
    cases completion <;> cases remaining <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem reference_returns_valid (owner : Nat) (socket : Option Socket) {c : Context}
    {r r' : ResourceState} {trace : List (Request × Completion)} {result : Result}
    (valid : c.Valid) (run : Run owner socket (reference c) r trace result r') :
    result.context.Valid ∧ result.status = 0 ∧ trace.length ≤ 2 := by
  cases c with
  | mk slot life =>
    cases life with
    | released | socketUnknown | startupUnknown =>
      simp only [reference] at run
      cases run
      exact ⟨valid, rfl, by decide⟩
    | started =>
      by_cases empty : slot = closed
      · simp only [reference, if_pos empty] at run
        obtain ⟨completion, rfl, out, status, _⟩ := cleanup_result owner socket run
        cases completion <;> simp [out, Context.Valid, Completion.result, status]
      · simp only [reference, if_neg empty] at run
        cases run with
        | call _ _ completion _ _ _ _ _ remaining =>
          cases completion with
          | ok =>
            obtain ⟨completion, rfl, out, status, _⟩ := cleanup_result owner socket remaining
            cases completion <;> simp [out, Context.Valid, Completion.result, status]
          | error _ _ =>
            cases remaining
            exact ⟨empty, rfl, by simp⟩

structure Authority (c : Context) (owner : Nat) (socket : Option Socket) (r : ResourceState) : Prop where
  referenceOwned : c.life = .started → r.hasReference owner
  noSocket : c.life = .started → c.slot = closed → socket = none
  socketOwned : c.life = .started → c.slot ≠ closed →
    ∃ h, socket = some h ∧ h.fd = c.slot ∧ r.descriptors h.fd = some h.identity

private theorem runCleanup (owner : Nat) (socket : Option Socket) (r : ResourceState)
    (completion : Completion) (allowed : dispatchAllowed owner socket r .cleanup) :
    Run owner socket cleanup r [(.cleanup, completion)] ⟨⟨closed, cleanupOutcome completion⟩, 0⟩
      (perform owner socket r .cleanup completion) := by
  unfold cleanup
  cases completion <;> exact .call _ _ _ _ _ _ _ allowed (.done _ _)

theorem referenceExists (c : Context) (closeReply cleanupReply : Completion)
    (owner : Nat) (socket : Option Socket) (r : ResourceState) (authority : Authority c owner socket r) :
    ∃ r', Run owner socket (reference c) r (expectedEffects c closeReply cleanupReply) ⟨expectedContext c closeReply cleanupReply, 0⟩ r' := by
  by_cases started : c.life = .started
  · have held := authority.referenceOwned started
    by_cases sentinel : c.slot = closed
    · have empty := authority.noSocket started sentinel
      have allowed : dispatchAllowed owner socket r .cleanup := by
        rw [empty]
        exact ⟨held, fun _ membership => False.elim (by simp at membership)⟩
      have run := runCleanup owner socket r cleanupReply allowed
      simp only [reference, started, sentinel, expectedEffects, expectedContext, if_true]
      exact ⟨_, by simpa only [sentinel] using run⟩
    · obtain ⟨h, actualSocket, fd, owned⟩ := authority.socketOwned started sentinel
      have close : dispatchAllowed owner socket r (.closeSocket c.slot) := ⟨held, h, actualSocket, fd, owned⟩
      rw [expectedEffects, if_pos started, if_neg sentinel, expectedContext, if_pos started, if_neg sentinel]
      simp only [reference, started, if_neg sentinel]
      cases response : closeReply with
      | ok =>
        let afterClose := perform owner socket r (.closeSocket c.slot) .ok
        have startup : dispatchAllowed owner socket afterClose .cleanup := by
          constructor
          · change (perform owner socket r (.closeSocket c.slot) .ok).hasReference owner
            rw [close_preserves_references]
            exact held
          · rw [actualSocket]
            intro peer hit
            have same : h = peer := by simpa using hit
            subst peer
            change (perform owner socket r (.closeSocket c.slot) .ok).descriptors h.fd ≠ some h.identity
            rw [actualSocket, ← fd, successful_close_releases_owned_socket owner h r owned]
            intro impossible
            contradiction
        have each := runCleanup owner socket afterClose cleanupReply startup
        have result : Run owner socket
            (.issue (.closeSocket c.slot) (fun reply => match reply with
              | .ok => cleanup
              | .error _ _ => .done ⟨⟨c.slot, .socketUnknown⟩, 0⟩))
            r ((.closeSocket c.slot, .ok) :: [(.cleanup, cleanupReply)])
            ⟨⟨closed, cleanupOutcome cleanupReply⟩, 0⟩
            (perform owner socket afterClose .cleanup cleanupReply) :=
          .call _ _ .ok _ _ _ _ close each
        exact ⟨_, by simpa only [activeEffects, activeOutcome, response, Completion.result, if_true] using result⟩
      | error error released =>
        have result : Run owner socket
            (.issue (.closeSocket c.slot) (fun reply => match reply with
              | .ok => cleanup
              | .error _ _ => .done ⟨⟨c.slot, .socketUnknown⟩, 0⟩))
            r [(.closeSocket c.slot, .error error released)] ⟨⟨c.slot, .socketUnknown⟩, 0⟩
            (perform owner socket r (.closeSocket c.slot) (.error error released)) :=
          .call _ _ (.error error released) _ _ _ _ close (.done _ _)
        have nonzero : (-1 : BitVec 32) ≠ 0 := by decide
        exact ⟨_, by simpa only [activeEffects, activeOutcome, response, Completion.result, if_neg nonzero] using result⟩
  · have skip : reference c = .done ⟨c, 0⟩ := by
      cases status : c.life
      · simp [reference, status]
      · exact False.elim (started status)
      · simp [reference, status]
      · simp [reference, status]
    rw [skip, expectedEffects, if_neg started, expectedContext, if_neg started]
    exact ⟨r, .done _ _⟩

end Discv5.ShellClose.Windows
