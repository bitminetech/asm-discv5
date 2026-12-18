import Reference.Discv5ShellOpen

namespace Discv5.ShellOpen

open Discv5.ShellSockaddr (SockaddrABI UDPEndpoint)
open Discv5.ShellClose.Linux (Word Socket closed)
open Discv5.ShellClose.Windows (Lifecycle Context Completion ResourceState)
open Discv5.ENREndpoint (Endpoint)

/-- The invocation owns a disjoint slice of the descriptor and reference
tables. A failed Windows release retains a record even when the underlying
resource is already gone. There is no outgoing call from either such state. -/
inductive Lease where
  | vacant
  | startup
  | live (h : Socket)
  | socketUnknown (h : Socket) (freed : Bool)
  | startupUnknown (freed : Bool)

def beforeSocket (abi : SockaddrABI) : Lease :=
  if winsock abi then .startup else .vacant

def Lease.socket : Lease → Option Socket
  | .live h | .socketUnknown h false => some h
  | _ => none

def Lease.reference (abi : SockaddrABI) : Lease → Bool
  | .vacant | .startupUnknown true => false
  | .live _ => winsock abi
  | _ => true

def install (abi : SockaddrABI) (owner : Nat) (r : ResourceState) (lease : Lease) : ResourceState :=
  { descriptors := fun fd => match lease.socket with
      | none => r.descriptors fd
      | some h => if fd = h.fd then some h.identity else r.descriptors fd
    hasReference := fun k => (k = owner ∧ lease.reference abi = true) ∨ r.hasReference k }

def afterClose (abi : SockaddrABI) (h : Socket) (c : Completion) : Lease :=
  if winsock abi && c.result != 0 then .socketUnknown h c.released else beforeSocket abi

def afterCleanup (c : Completion) : Lease :=
  if c.result = 0 then .vacant else .startupUnknown c.released

/-- Each edge ends a synchronous request with the matching receipt. The
socket cannot be used before acquisition or after an attempted close. A
startup reference cannot be dropped while a socket is outstanding. -/
inductive Authorized (abi : SockaddrABI) (e : UDPEndpoint) (r : ResourceState) :
    Lease → Effect → Lease → Prop
  | errnoAddress (mac : darwin abi) : Authorized abi e r .vacant .errnoAddress .vacant
  | startupOk (v) (win : winsock abi) :
      Authorized abi e r .vacant (.startup 0x202 (.ok v)) .startup
  | startupFailed (err) (win : winsock abi) :
      Authorized abi e r .vacant (.startup 0x202 (.error err)) .vacant
  | acquired (h) (fresh : Fresh abi r h) :
      Authorized abi e r (beforeSocket abi) (.socket (domain abi e) 2 0 (.ok h)) (.live h)
  | denied (err) :
      Authorized abi e r (beforeSocket abi) (.socket (domain abi e) 2 0 (.error err)) (beforeSocket abi)
  | dual (h result) (ipv6 : family e = 6) :
      Authorized abi e r (.live h) (.setOption h 41 (v6only abi) 0 4 result) (.live h)
  | mode (h result) (win : winsock abi) :
      Authorized abi e r (.live h) (.ioctl h 0x8004667e 1 result) (.live h)
  | bind (h result) :
      Authorized abi e r (.live h) (.bind h (bindBytes abi e) result) (.live h)
  | name (h result) :
      Authorized abi e r (.live h) (.name h 128 result) (.live h)
  | close (h result) (detached : winsock abi = false → result.released = true) :
      Authorized abi e r (.live h) (.close h result) (afterClose abi h result)
  | cleanup (result) (win : winsock abi) :
      Authorized abi e r .startup (.cleanup result) (afterCleanup result)

def lookupCost {α : Type} : Reply α → Nat
  | .ok _ => 0
  | .error _ => 1

/-- Charge even the error lookups that are implicit in the Linux syscall
ABI. Startup returns the error directly. Teardown ignores secondary errors. -/
def callCost : Effect → Nat
  | .socket _ _ _ result => 1 + lookupCost result
  | .setOption _ _ _ _ _ result | .ioctl _ _ _ result | .bind _ _ result => 1 + lookupCost result
  | .name _ _ result => 1 + lookupCost result
  | _ => 1

def liveContext (abi : SockaddrABI) (h : Socket) : Context :=
  ⟨h.fd, if winsock abi then .started else .released⟩

inductive Published (abi : SockaddrABI) (e : UDPEndpoint) (r : ResourceState) :
    Lease → Output → Prop
  | failed (err) (nonzero : err ≠ 0) :
      Published abi e r .vacant (failure err).output
  | unresolvedSocket (h freed err) (win : winsock abi) (fresh : Fresh abi r h) (nonzero : err ≠ 0) :
      Published abi e r (.socketUnknown h freed) (failure err .socketUnknown h.fd).output
  | unresolvedStartup (freed err) (win : winsock abi) (nonzero : err ≠ 0) :
      Published abi e r (.startupUnknown freed) (failure err .startupUnknown).output
  | opened (h address) (fresh : Fresh abi r h) (localName : LocalAddress e address) :
      Published abi e r (.live h)
        ⟨liveContext abi h, 0, (Discv5.ShellEndpoint.reference address).2, 0, 56, 6⟩

inductive Run (abi : SockaddrABI) (e : UDPEndpoint) (r : ResourceState) :
    Lease → List Effect → Lease → Prop
  | nil (s) : Run abi e r s [] s
  | step {s t u op ops} (dispatch : Authorized abi e r s op t) (rest : Run abi e r t ops u) :
      Run abi e r s (op :: ops) u

structure Safe (abi : SockaddrABI) (e : UDPEndpoint) (r : ResourceState)
    (s : Lease) (budget : Nat) (p : Plan) : Prop where
  issued : ∃ t, Run abi e r s p.effects t ∧ Published abi e r t p.output
  bounded : (p.effects.map callCost).sum ≤ budget

end Discv5.ShellOpen
