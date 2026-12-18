import Proofs.Discv5ShellOpenOwnership
import Proofs.Discv5ShellEndpointReference

namespace Discv5.ShellOpen

open Discv5.ShellSockaddr (SockaddrABI UDPEndpoint)
open Discv5.ShellClose.Linux (Word Socket closed Owns)
open Discv5.ShellClose.Windows (ResourceState Authority)
open Discv5.ShellEndpoint (Sockaddr udpPort reference_words)
open Discv5.ENREndpoint (Endpoint nativePort)

variable {abi : SockaddrABI} {e : UDPEndpoint} {owner : Nat} {r : ResourceState}
  {q : Replies} {h : Socket} {s t : Lease} {out : Output}

theorem bindExtent (abi : SockaddrABI) (e : UDPEndpoint) :
    (bindBytes abi e).length = if family e = 4 then 16 else 28 := by
  cases e <;> simp [bindBytes,
    family, Discv5.ShellSockaddr.sockaddr, Discv5.ShellSockaddr.encoded,
    Discv5.ShellSockaddr.Layout.bytes]

theorem boundEndpoint {addr : Sockaddr} (valid : LocalAddress e addr) :
    let pair := Discv5.ShellEndpoint.reference addr
    pair.1 = 1 ∧ pair.2.port = nativePort (udpPort addr) ∧
      0 < pair.2.port.toNat ∧ pair.2.port.toNat < 2^16 ∧
      ((pair.2.family = 4 ∧ pair.2.low.toNat < 2^32 ∧ pair.2.high = 0) ∨ pair.2.family = 6) := by
  obtain ⟨tag, nz⟩ := valid
  have range : 0 < (nativePort (udpPort addr)).toNat ∧
      (nativePort (udpPort addr)).toNat < 2^16 := by
    have size := (udpPort addr).toNat_lt
    have positive : (udpPort addr).toNat ≠ 0 :=
      fun eq => nz (UInt16.toNat_inj.mp eq)
    simp only [nativePort, BitVec.toNat_ofNat]
    omega
  rw [reference_words, tag]
  split
  · simp [range.1, range.2]
    omega
  · cases Discv5.ShellEndpoint.ipv4Mapped addr <;>
      simp [range.1, range.2] <;> omega

theorem Published.basic (record : Published abi e r t out) :
    out.status = 0 ∧ out.kind = 6 ∧ out.size = 56 ∧
      (out.error ≠ 0 → out.endpoint = Endpoint.empty) ∧
      (out.error = 0 → ∃ h addr, t = .live h ∧ out.context = liveContext abi h ∧
        Fresh abi r h ∧ LocalAddress e addr ∧
        Discv5.ShellEndpoint.reference addr = (1, out.endpoint)) := by
  cases record with
  | failed err nz => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun eq => (nz eq).elim⟩
  | unresolvedStartup freed err win nz => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun eq => (nz eq).elim⟩
  | unresolvedSocket h freed err win fresh nz => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun eq => (nz eq).elim⟩
  | opened h addr fresh localName =>
    exact ⟨rfl, rfl, rfl, fun ne => (ne rfl).elim,
      fun _ => ⟨h, addr, rfl, rfl, fresh, localName, Prod.ext (boundEndpoint localName).1 rfl⟩⟩

theorem Published.posix (record : Published abi e r t out) (posix : winsock abi = false) :
    out.context.slot = Discv5.ShellClose.Linux.slot t.socket ∧
      Owns (install abi owner r t).descriptors t.socket ∧ t.reference abi = false := by
  cases record with
  | failed => exact ⟨rfl, trivial, rfl⟩
  | unresolvedStartup _ _ win | unresolvedSocket _ _ _ win => simp [posix] at win
  | opened h addr fresh _ =>
    exact ⟨rfl, ⟨fresh.2.1 posix, by simp [install, Lease.socket]⟩, posix⟩

theorem Published.windows (record : Published .windows e r t out) :
    out.context.Valid ∧ Authority out.context owner t.socket (install .windows owner r t) ∧
    (out.context.reusable ↔ t = .vacant) := by
  cases record with
  | failed | unresolvedStartup =>
    simp [failure, Discv5.ShellClose.Windows.Context.Valid,
      Discv5.ShellClose.Windows.Context.reusable]
    constructor <;> simp
  | unresolvedSocket h freed err win fresh nz =>
    simp [failure, Discv5.ShellClose.Windows.Context.Valid, fresh.1,
      Discv5.ShellClose.Windows.Context.reusable]
    constructor <;> simp
  | opened h addr fresh _ =>
    refine ⟨trivial, ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ eq => (fresh.1 eq).elim,
      fun _ _ => ⟨h, rfl, rfl, ?_⟩⟩, ?_⟩
    · simp [install, Lease.socket]
    · simp [Discv5.ShellClose.Windows.Context.reusable, liveContext, winsock]

theorem install_peers (other : Nat) (apart : other ≠ owner) (fd : Word)
    (outside : ∀ h ∈ t.socket, fd ≠ h.fd) :
    ((install abi owner r t).hasReference other ↔ r.hasReference other) ∧
    (install abi owner r t).descriptors fd = r.descriptors fd := by
  simp only [install, apart, false_and, false_or, true_and]
  cases eq : t.socket with
  | none => rfl
  | some h => exact if_neg (outside h eq)

theorem unresolved_stops {op : Effect} (dispatch : Authorized abi e r s op t) :
    (∀ h freed, s ≠ .socketUnknown h freed) ∧ (∀ freed, s ≠ .startupUnknown freed) := by
  cases dispatch <;> simp [beforeSocket] <;> split <;> simp

/-- The environment may interleave changes to independent descriptor and
startup slots. Only the allocated descriptor and this owner's startup token
must remain available for the same response schedule. -/
theorem Ready.peer {other : ResourceState} (env : Ready abi e owner r q)
    (slot : ∀ sock, q.socket = .ok sock → other.descriptors sock.fd = r.descriptors sock.fd)
    (token : other.hasReference owner ↔ r.hasReference owner) :
    Ready abi e owner other q := by
  refine ⟨fun used => env.unused (token.mp used), env.startup, ?_, env.dual,
    env.nonblocking, env.bind, env.name, env.detach⟩
  have valid := env.socket
  cases eq : q.socket with
  | error _ => rw [eq] at valid; exact valid
  | ok sock =>
    rw [eq] at valid
    exact ⟨valid.1, valid.2.1, (slot sock eq).trans valid.2.2⟩

theorem initialInstall (abi : SockaddrABI) (owner : Nat) (r : ResourceState) :
    install abi owner r .vacant = r := by
  have same : (fun k => (k = owner ∧ Lease.reference abi .vacant = true) ∨
      r.hasReference k) = r.hasReference := by
    funext k
    simp [Lease.reference]
  exact congrArg (ResourceState.mk r.descriptors) same

theorem cleanupUnknown (env : Ready .windows e owner r q) (freed : Bool) :
    let last := install .windows owner r (.startupUnknown freed)
    last.descriptors = r.descriptors ∧ (last.hasReference owner ↔ freed = false) := by
  cases freed <;> simp [install, Lease.socket, Lease.reference, env.unused]

theorem closeUnknown (fresh : Fresh .windows r h) (freed : Bool) :
    let last := install .windows owner r (.socketUnknown h freed)
    last.hasReference owner ∧
      last.descriptors h.fd = (if freed then none else some h.identity) := by
  cases freed <;> simp [install, Lease.socket, Lease.reference, fresh.2.2]

end Discv5.ShellOpen
