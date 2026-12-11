import Proofs.Discv5NodeAddRISCV64EndpointPeer
import Proofs.Discv5NodeAddRISCV64PeerReplay
import Proofs.Discv5ENREndpointRISCV64Concurrency

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.ENREndpoint.RISCV64 (Observation Footprint observationAt)

private theorem endpoint_script_peer {p : Placement} {s start finish : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {events : List Footprint}
    (call : Discv5.ENREndpoint.RISCV64.Script (endpointPlacement p (endpointEntered p s base))
      (Discv5.ENREndpoint.RISCV64.pc (endpointEntered p s base))
      (Discv5.ENREndpoint.RISCV64.source (endpointEntered p s base))
      (Discv5.ENREndpoint.RISCV64.destination (endpointEntered p s base))
      (Discv5.ENREndpoint.RISCV64.link (endpointEntered p s base))
      (endpointEntered p s base) start events finish) :
    PeerReplay p s base start ((events.map (observationAt
      (Discv5.ENREndpoint.RISCV64.pc (endpointEntered p s base)))).map endpointAccess) finish := by
  let u := endpointEntered p s base
  let place := endpointPlacement p u
  obtain ⟨_, _, atEntry, atLink⟩ := endpoint_prepared entry
  obtain ⟨_, _, input, output, _, _, _⟩ := endpoint_registers entry
  have pc : Discv5.ENREndpoint.RISCV64.pc u = childPC base .endpoint := by
    change (u.regs.get? .PC).getD 0 = _
    rw [atEntry]; rfl
  have link : Discv5.ENREndpoint.RISCV64.link u = resumePC base 38 := by
    change (u.regs.get? .x1).getD 0 = _
    rw [atLink]; rfl
  have src : Discv5.ENREndpoint.RISCV64.source u = enrBase s := by
    change (u.regs.get? .x10).getD 0 = _
    rw [input]; rfl
  have dst : Discv5.ENREndpoint.RISCV64.destination u = (endpointBuffer s).base := by
    change (u.regs.get? .x11).getD 0 = _
    rw [output]; rfl
  have admitted {peer : Address} (outside : PeerOutside p s base peer) :
      Discv5.ENREndpoint.RISCV64.Peer place u peer := by
    refine ⟨outside.1,?_,?_⟩
    · intro address owned
      unfold Discv5.ENREndpoint.RISCV64.leased at owned
      rw [pc,src] at owned
      exact outside.2 address (owned.elim (fun code => .inl (endpoint_text code))
        (fun inp => .inr (.inl (endpoint_input entry inp))))
    · rw [dst]
      rintro ⟨address, owned, equal⟩
      exact outside.2 address (.inr (.inr (endpoint_output entry owned))) equal
  dsimp only [u] at pc link
  induction call with
  | done => exact .done _
  | next i regs stable known atPC atLR loan out head _ ih =>
    refine .next (.endpoint (by simpa only [pc,link] using head.replay)) (fun peer byte outside => ?_) ih
    have one := Discv5.ENREndpoint.RISCV64.Script.next i regs stable known atPC atLR loan out head (.done _)
    have peerRun := one.patch_all (endpoint_entry entry) peer byte (admitted outside)
    exact .endpoint (by simpa only [pc,link] using peerRun)

theorem endpoint_peer_replay {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) {trace : List Observation}
    (completed : Discv5.ENREndpoint.RISCV64.Completed (endpointEntered p s base) t trace) :
    PeerReplay p s base (endpointEntered p s base) (trace.map endpointAccess) t := by
  obtain ⟨verified, traceEq⟩ := Discv5.ENREndpoint.RISCV64.exact_completed (endpoint_entry entry) completed
  rw [traceEq]
  exact endpoint_script_peer entry verified.script

end Discv5.NodeAdd.RISCV64
