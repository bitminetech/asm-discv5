import Proofs.Discv5ShellOpenRISCV64LinuxDeterminism

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)


set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem siteUnique {base : Address} {i j : Slot} (eq : sitePC base i = sitePC base j) : i = j := by
  have injective : ∀ i j : Slot, BitVec.ofNat 64 (siteAt i).offset = BitVec.ofNat 64 (siteAt j).offset →
      i = j := by decide +kernel
  exact injective i j ((BitVec.add_right_inj _).mp eq)

theorem not_sockaddr {base : Address} {i : Slot} : sitePC base i ≠ sockaddrBase base := by
  have different : ∀ i : Slot, BitVec.ofNat 64 (siteAt i).offset ≠ -432#64 := by decide +kernel
  intro eq
  rw [sitePC, sockaddrBase, BitVec.sub_eq_add_neg] at eq
  exact different i ((BitVec.add_right_inj _).mp eq)

theorem not_endpoint {base : Address} {i : Slot} : sitePC base i ≠ endpointBase base := by
  have different : ∀ i : Slot, BitVec.ofNat 64 (siteAt i).offset ≠ -288#64 := by decide +kernel
  intro eq
  rw [sitePC, endpointBase, BitVec.sub_eq_add_neg] at eq
  exact different i ((BitVec.add_right_inj _).mp eq)

theorem publicSocket {p : Layout} {left right} {s t : Machine}
    (a : SocketShape p left s) (b : SocketShape p right t) :
    Discv5.ShellSockaddr.RISCV64.Linux.PublicEq s t left right := by
  obtain ⟨pc, ra, src, dst, tag, fam⟩ := a
  obtain ⟨pc', ra', src', dst', tag', fam'⟩ := b
  exact ⟨pc.trans pc'.symm, ra.trans ra'.symm, src.trans src'.symm, dst.trans dst'.symm,
    tag.trans tag'.symm, fam.trans fam'.symm⟩

theorem publicEndpoint {p : Layout} {q : Replies} {left right} {s t : Machine}
    (a : NameShape p q left s) (b : NameShape p q right t) :
    Discv5.ShellEndpoint.LinuxRISCV64.PublicEq s t left right := by
  obtain ⟨pc, ra, src, dst, v, reply, fam, sixth⟩ := a
  obtain ⟨pc', ra', src', dst', v', reply', fam', sixth'⟩ := b
  cases reply.symm.trans reply'
  refine ⟨pc.trans pc'.symm, ra.trans ra'.symm, src.trans src'.symm, dst.trans dst'.symm,
    by rw [fam, fam'], by rw [fam, fam'], ?_, ?_⟩
  · intro ipv6
    have h := fam.symm.trans ipv6
    unfold Discv5.ShellEndpoint.LinuxRISCV64.zeroPrefix
    rw [(sixth h).1, (sixth h).2, (sixth' h).1, (sixth' h).2]
  · intro ipv6 _
    have h := fam.symm.trans ipv6
    rw [(sixth h).2, (sixth' h).2]

theorem Guide.unique {p : Layout} {q : Replies} {a b stop : Address} {trace other effects actual}
    (left : Guide p q a trace effects stop) (right : Guide p q b other actual p.stop)
    (pos : a = b) (logs : effects = actual) (exit : stop = p.stop) : trace = other := by
  induction left generalizing b other actual with
  | done =>
    cases right with
    | done => rfl
    | ordinary _ _ live | trap _ _ _ live | sockaddr live | endpoint live =>
      exact (live (pos.symm.trans exit)).elim
  | ordinary i normal live later ih =>
    cases right with
    | done => exact (live pos).elim
    | ordinary j _ _ tail =>
      cases siteUnique pos
      rw [ih tail rfl logs exit]
    | trap j _ trap => cases siteUnique pos; exact (normal trap).elim
    | sockaddr => exact (not_sockaddr pos).elim
    | endpoint => exact (not_endpoint pos).elim
  | trap i receipt trap live later ih =>
    cases right with
    | done => exact (live pos).elim
    | ordinary j normal => cases siteUnique pos; exact (normal trap).elim
    | trap j _ _ _ tail =>
      cases siteUnique pos
      obtain ⟨head, rest⟩ := List.cons.inj logs
      rw [head, ih tail rfl rest exit]
    | sockaddr => exact (not_sockaddr pos).elim
    | endpoint => exact (not_endpoint pos).elim
  | sockaddr live entry shape child later ih =>
    cases right with
    | done => exact (live pos).elim
    | ordinary | trap => exact (not_sockaddr pos.symm).elim
    | endpoint => exact (sockaddrNotEndpoint _ pos).elim
    | sockaddr _ entry' shape' child' tail =>
      have obs := RISCV64.Linux.discv5_shell_sockaddr.equal.publicTrace _ _ _ _ _ _ _ _
        entry entry' (publicSocket shape shape') child child'
      rw [obs.1, ih tail rfl logs exit]
  | endpoint live entry shape child later ih =>
    cases right with
    | done => exact (live pos).elim
    | ordinary | trap => exact (not_endpoint pos.symm).elim
    | sockaddr => exact (sockaddrNotEndpoint _ pos.symm).elim
    | endpoint _ entry' shape' child' tail =>
      have obs := RISCV64.Linux.discv5_shell_endpoint.equal.publicTrace _ _ _ _ _ _ _ _
        entry entry' (publicEndpoint shape shape') child child'
      rw [obs.1, ih tail rfl logs exit]


end Discv5.ShellOpen.RISCV64.Linux
