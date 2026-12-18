import Proofs.Discv5ShellOpenX86_64WindowsDeterminism

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def combined (g h : Grants) : Grants :=
  ⟨fun a => g.executable a ∨ h.executable a, fun a => g.readable a ∨ h.readable a,
    fun a => g.writable a ∨ h.writable a⟩

theorem joinSockaddr {g : Grants} {s : Cpu}
    (entry : Discv5.ShellSockaddr.X86_64.Entry .windows g s) (other : Grants) :
    Discv5.ShellSockaddr.X86_64.Entry .windows (combined g other) s := by
  exact { entry with
    codeGrant := fun a hit => ⟨.inl (entry.codeGrant a hit).1, (entry.codeGrant a hit).2⟩
    readGrant := fun a hit => ⟨.inl (entry.readGrant a hit).1, (entry.readGrant a hit).2⟩
    writeGrant := fun a hit => ⟨.inl (entry.writeGrant a hit).1, (entry.writeGrant a hit).2⟩
    returnExec := .inl entry.returnExec }

theorem joinEndpoint {g : Grants} {s : Cpu}
    (entry : Discv5.ShellEndpoint.X86_64.Entry .windows g s) (other : Grants) :
    Discv5.ShellEndpoint.X86_64.Entry .windows (combined g other) s := by
  exact { entry with
    codeGrant := fun a hit => ⟨.inl (entry.codeGrant a hit).1, (entry.codeGrant a hit).2⟩
    readGrant := fun a hit => ⟨.inl (entry.readGrant a hit).1, (entry.readGrant a hit).2⟩
    writeGrant := fun a hit => ⟨.inl (entry.writeGrant a hit).1, (entry.writeGrant a hit).2⟩
    returnExec := .inl entry.returnExec }

theorem combinedComm (g h : Grants) : combined g h = combined h g := by
  unfold combined
  congr 1 <;> funext a <;> exact propext or_comm

theorem publicSocket {p : Layout} {s t : Cpu} (l : SocketShape p s) (r : SocketShape p t) :
    Discv5.ShellSockaddr.X86_64.SamePublic s t := by
  obtain ⟨pc, src, dst, sock, tag, sp, ra⟩ := l
  obtain ⟨pc', src', dst', sock', tag', sp', ra'⟩ := r
  exact ⟨pc.trans pc'.symm, src.trans src'.symm, dst.trans dst'.symm, sock.trans sock'.symm,
    tag.trans tag'.symm, sp.trans sp'.symm, ra.trans ra'.symm⟩

theorem publicEndpoint {p : Layout} {q : Replies} {s t : Cpu} (l : NameShape p q s) (r : NameShape p q t) :
    Discv5.ShellEndpoint.X86_64.SamePublic .windows s t := by
  obtain ⟨pc, src, dst, sp, ra, a, name, tag, fields⟩ := l
  obtain ⟨pc', src', dst', sp', ra', a', name', tag', fields'⟩ := r
  cases name.symm.trans name'
  refine ⟨pc.trans pc'.symm, src.trans src'.symm, dst.trans dst'.symm, sp.trans sp'.symm,
    ra.trans ra'.symm, tag.trans tag'.symm, ?_, ?_⟩
  · intro h
    have v6 := tag.symm.trans h
    rw [(fields v6).1, (fields' v6).1]
  · intro h _
    have v6 := tag.symm.trans h
    rw [(fields v6).2, (fields' v6).2]

private theorem exclusive {i j : Slot} {op : Operation}
    (a : regular i.val = true) (b : atSite j.val = some op)
    (eq : i.val = j.val) : False := by
  unfold regular at a
  rw [eq, b] at a
  contradiction

def SameHome (flags other : Clobbers) : Prop :=
  ∀ op, (flags op).homeWrites.map (fun x => x.1.val) = (other op).homeWrites.map (fun x => x.1.val)

theorem Guide.unique {flags otherFlags : Clobbers} {p : Layout} {q : Replies} {a b stop : Nat} {trace other effects actual}
    (left : Guide p q flags a trace effects stop) (right : Guide p q otherFlags b other actual 107)
    (pos : a = b) (logs : effects = actual) (exit : stop = 107) (homes : SameHome flags otherFlags) : trace = other := by
  induction left generalizing b other actual with
  | done =>
    cases right with
    | done => rfl
    | ordinary _ normal => rw [← pos, exit] at normal; contradiction
    | native _ _ _ native => rw [← pos, exit] at native; contradiction
    | sockaddr | endpoint => omega
  | ordinary i normal later ih =>
    cases right with
    | done => rw [pos] at normal; contradiction
    | ordinary j _ tail =>
      cases Fin.ext pos
      rw [ih tail rfl logs exit]
    | native j _ _ native => exact (exclusive normal native pos).elim
    | sockaddr | endpoint => rw [pos] at normal; contradiction
  | native i op receipt native later ih =>
    cases right with
    | done => rw [pos] at native; contradiction
    | ordinary j normal => exact (exclusive normal native pos.symm).elim
    | native j op' _ site tail =>
      cases Fin.ext pos
      cases Option.some.inj (native.symm.trans site)
      obtain ⟨head, rest⟩ := List.cons.inj logs
      rw [head, ih tail rfl rest exit, requestTrace, requestTrace, homes op]
    | sockaddr | endpoint => rw [pos] at native; contradiction
  | sockaddr entry shape child later ih =>
    cases right with
    | done | endpoint => contradiction
    | ordinary _ normal => rw [← pos] at normal; contradiction
    | native _ _ _ native => rw [← pos] at native; contradiction
    | sockaddr entry' shape' child' tail =>
      have obs := X86_64.Windows.discv5_shell_sockaddr.equal.publicTrace _ _ _ _ _ _ _
        (joinSockaddr entry _) (by rw [combinedComm]; exact joinSockaddr entry' _)
        (publicSocket shape shape') child child'
      rw [obs, ih tail rfl logs exit]
  | endpoint entry shape child later ih =>
    cases right with
    | done | sockaddr => contradiction
    | ordinary _ normal => rw [← pos] at normal; contradiction
    | native _ _ _ native => rw [← pos] at native; contradiction
    | endpoint entry' shape' child' tail =>
      have obs := X86_64.Windows.discv5_shell_endpoint.equal.publicTrace _ _ _ _ _ _ _
        (joinEndpoint entry _) (by rw [combinedComm]; exact joinEndpoint entry' _)
        (publicEndpoint shape shape') child child'
      rw [obs, ih tail rfl logs exit]

end Discv5.ShellOpen.X86_64.Windows
