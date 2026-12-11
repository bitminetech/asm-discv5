import Proofs.Discv5NodeAddRISCV64Endpoint

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.ENREndpoint.RISCV64 (Observation)

theorem endpoint_peer {p : Placement} {s t mid : Machine} {base peer : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {before after events : List Observation} (byte : BitVec 8)
    (outside : PeerOutside p s base peer)
    (completed : Discv5.ENREndpoint.RISCV64.Completed (endpointEntered p s base) t events)
    (head : Discv5.ENREndpoint.RISCV64.Replay (childPC base .endpoint) (resumePC base 38)
      (endpointEntered p s base) before mid)
    (suffix : Discv5.ENREndpoint.RISCV64.Replay (childPC base .endpoint) (resumePC base 38) mid after t)
    (split : events = before ++ after) :
    Replay base (continuation s) (patch mid peer byte) (after.map endpointAccess) (patch t peer byte) := by
  let u := endpointEntered p s base
  let place := endpointPlacement p u
  obtain ⟨_, _, atEntry, atLink⟩ := endpoint_prepared entry
  obtain ⟨_, _, input, output, _, _, _⟩ := endpoint_registers entry
  have pc : Discv5.ENREndpoint.RISCV64.pc u = childPC base .endpoint := by
    change ((endpointEntered p s base).regs.get? .PC).getD 0 = _
    rw [atEntry]; rfl
  have link : Discv5.ENREndpoint.RISCV64.link u = resumePC base 38 := by
    change ((endpointEntered p s base).regs.get? .x1).getD 0 = _
    rw [atLink]; rfl
  have src : Discv5.ENREndpoint.RISCV64.source u = enrBase s := by
    change ((endpointEntered p s base).regs.get? .x10).getD 0 = _
    rw [input]; rfl
  have dst : Discv5.ENREndpoint.RISCV64.destination u = (endpointBuffer s).base := by
    change ((endpointEntered p s base).regs.get? .x11).getD 0 = _
    rw [output]; rfl
  have admitted : Discv5.ENREndpoint.RISCV64.Peer place u peer := by
    refine ⟨outside.1,?_,?_⟩
    · intro address owned
      unfold Discv5.ENREndpoint.RISCV64.leased at owned
      rw [pc,src] at owned
      exact outside.2 address (owned.elim (fun code => .inl (endpoint_text code))
        (fun inp => .inr (.inl (endpoint_input entry inp))))
    · rw [dst]
      rintro ⟨address, owned, equal⟩
      exact outside.2 address (.inr (.inr (endpoint_output entry owned))) equal
  have patched := RISCV64.discv5_enr_endpoint.equal.concurrency place u t events
    (endpoint_entry entry) completed peer byte admitted mid before after
    (by simpa only [pc,link] using head) (by simpa only [pc,link] using suffix) split
  rw [pc,link] at patched
  exact endpoint_replay entry patched

end Discv5.NodeAdd.RISCV64
