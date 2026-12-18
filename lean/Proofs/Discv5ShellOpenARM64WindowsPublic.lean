import Proofs.Discv5ShellOpenARM64WindowsSynchronize

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt} {old : Option UInt32}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellEndpoint (Sockaddr)


theorem Directed.public {owner owner' : State} {trace other actual old last last'}
    (e : Entry ep owner) (left : Directed owner c s trace effects t old last)
    (right : Directed owner' c u other actual z old last')
    (same : layout owner = layout owner') (pos : s.pc = u.pc) (eq : effects = actual)
    (aligned : AlignedLink owner s u)
    (returns : t.pc = continuation owner) (returns' : z.pc = continuation owner') :
    trace = other := by
  have bases : owner.pc = owner'.pc := congrArg Layout.pc same
  have stops : continuation owner = continuation owner' := congrArg Layout.stop same
  have targets : api owner = api owner' := congrArg Layout.target same
  induction left generalizing u other actual last' with
  | done =>
    cases right with
    | done => rfl
    | ordinary _ _ _ live | stub _ _ _ live | native _ _ _ live | sockaddr _ live | endpoint _ live =>
      exact (live (pos.symm.trans (returns.trans stops))).elim
  | ordinary i ins fetch live normal loan loc progress step tail ih =>
    cases right with
    | done => exact (live (pos.trans (returns'.trans stops.symm))).elim
    | ordinary j ins' fetch' _ _ _ loc' progress' step' tail' =>
      have ij := pc_unique owner.pc (j := j) (fetch.2.1.symm.trans (pos.trans (by rw [bases]; exact fetch'.2.1)))
      subst j
      obtain rfl := Option.some.inj (fetch.2.2.1.symm.trans fetch'.2.2.1)
      have next := after_instruction (c := c) (owner' := owner') fetch pos progress step step'
      rw [same] at loc progress
      rw [pos] at progress
      rw [loc.same loc' pos i, ih tail' (progress.trans progress'.symm) eq next returns]
    | stub op' j fetch' =>
      have atRight := pos.trans (show u.pc = stubPC owner.pc op' j by rw [bases]; exact fetch'.2.1)
      exact (slot_not_stub (fetch.2.1.symm.trans atRight)).elim
    | native op' _ pc' =>
      have atRight := pos.trans (show u.pc = api owner op' by rw [targets]; exact pc')
      exact (slot_not_api e (fetch.2.1.symm.trans atRight)).elim
    | sockaddr pc' =>
      have atRight := pos.trans (show u.pc = sockaddrBase owner.pc by rw [bases]; exact pc')
      exact (slot_not_sockaddr (fetch.2.1.symm.trans atRight)).elim
    | endpoint pc' =>
      have atRight := pos.trans (show u.pc = endpointBase owner.pc by rw [bases]; exact pc')
      exact (slot_not_endpoint (fetch.2.1.symm.trans atRight)).elim
  | @stub start next final trace effects old last op i fetch live loan address progress step tail ih =>
    cases right with
    | done => exact (live (pos.trans (returns'.trans stops.symm))).elim
    | ordinary j _ fetch' =>
      have atRight := pos.trans (show u.pc = pcAt owner.pc j by rw [bases]; exact fetch'.2.1)
      exact (slot_not_stub (atRight.symm.trans fetch.2.1)).elim
    | stub op' j fetch' _ _ address' progress' step' tail' =>
      have idx := stub_unique (base := owner.pc) (op' := op') (j := j)
        (fetch.2.1.symm.trans (pos.trans (by rw [bases]; exact fetch'.2.1)))
      obtain ⟨rfl, rfl⟩ := idx
      have lr : continuation start = continuation u := by
        rcases aligned with h | bad | ⟨k, site⟩
        · exact h
        · exact (live bad).elim
        · exact (slot_not_stub (site.symm.trans fetch.2.1)).elim
      rw [bases] at address
      rw [targets, pos] at progress
      rw [stub_public pos address address', ih tail' (progress.trans progress'.symm) eq
        (Or.inl (by rw [← step, ← step', stub_link, stub_link, lr])) returns]
    | native op' _ pc' =>
      have atRight := pos.trans (show u.pc = api owner op' by rw [targets]; exact pc')
      exact (stub_not_api e (fetch.2.1.symm.trans atRight)).elim
    | sockaddr pc' =>
      have atRight := pos.trans (show u.pc = sockaddrBase owner.pc by rw [bases]; exact pc')
      exact (stub_not_sockaddr (fetch.2.1.symm.trans atRight)).elim
    | endpoint pc' =>
      have atRight := pos.trans (show u.pc = endpointBase owner.pc by rw [bases]; exact pc')
      exact (stub_not_endpoint (fetch.2.1.symm.trans atRight)).elim
  | @native start final trace effects old last op running pc live link stack loan licensed tail ih =>
    cases right with
    | done => exact (live (pos.trans (returns'.trans stops.symm))).elim
    | ordinary j _ fetch' =>
      have atRight := pos.trans (show u.pc = pcAt owner.pc j by rw [bases]; exact fetch'.2.1)
      exact (slot_not_api e (atRight.symm.trans pc)).elim
    | stub op' j fetch' =>
      have atRight := pos.trans (show u.pc = stubPC owner.pc op' j by rw [bases]; exact fetch'.2.1)
      exact (stub_not_api e (atRight.symm.trans pc)).elim
    | native op' _ pc' _ _ _ _ _ tail' =>
      rw [← targets] at pc'
      obtain rfl := e.distinct op op' (pc.symm.trans (pos.trans pc'))
      obtain ⟨head, rest⟩ := List.cons.inj eq
      have args := congrArg Receipt.call head
      simp only [observed] at args
      have lr : continuation start = continuation u := by
        rcases aligned with h | bad | ⟨k, site⟩
        · exact h
        · exact (live bad).elim
        · exact (slot_not_api e (site.symm.trans pc)).elim
      rw [pos, args, ih tail' lr rest (Or.inr (Or.inr (by
        rcases link with next | ⟨_, next⟩
        · exact ⟨_, next⟩
        · exact ⟨_, next⟩))) returns]
    | sockaddr pc' =>
      have atRight := pos.trans (show u.pc = sockaddrBase owner.pc by rw [bases]; exact pc')
      exact (sockaddr_not_api e (atRight.symm.trans pc)).elim
    | endpoint pc' =>
      have atRight := pos.trans (show u.pc = endpointBase owner.pc by rw [bases]; exact pc')
      exact (endpoint_not_api e (atRight.symm.trans pc)).elim
  | sockaddr pc live link stack checked source target shape child tail ih =>
    cases right with
    | done => exact (live (pos.trans (returns'.trans stops.symm))).elim
    | ordinary j _ fetch' =>
      have atRight := pos.trans (show u.pc = pcAt owner.pc j by rw [bases]; exact fetch'.2.1)
      exact (slot_not_sockaddr (atRight.symm.trans pc)).elim
    | stub op' j fetch' =>
      have atRight := pos.trans (show u.pc = stubPC owner.pc op' j by rw [bases]; exact fetch'.2.1)
      exact (stub_not_sockaddr (atRight.symm.trans pc)).elim
    | native op' _ pc' =>
      have atRight := pos.trans (show u.pc = api owner op' by rw [targets]; exact pc')
      exact (sockaddr_not_api e (pc.symm.trans atRight)).elim
    | sockaddr pc' _ link' _ checked' _ _ shape' child' tail' =>
      rw [same] at shape
      have retSlot := link
      rw [bases] at link
      have lr := link.trans link'.symm
      have pub : Discv5.ShellSockaddr.ARM64.SamePublic _ _ :=
        ⟨pos, shape.1.trans shape'.1.symm, shape.2.1.trans shape'.2.1.symm,
          shape.2.2.1.trans shape'.2.2.1.symm, shape.2.2.2.trans shape'.2.2.2.symm, lr⟩
      have obs := ARM64.Windows.discv5_shell_sockaddr.equal.publicTrace _ _ _ _ _ _ checked checked' pub child child'
      have out := (ARM64.Windows.discv5_shell_sockaddr.equal.abi _ _ _ checked child).2.1
      have out' := (ARM64.Windows.discv5_shell_sockaddr.equal.abi _ _ _ checked' child').2.1
      rw [obs, ih tail' (out.trans (lr.trans out'.symm)) eq
        (Or.inr (Or.inr ⟨_, out.trans retSlot⟩)) returns]
    | endpoint pc' =>
      have atRight := pos.trans (show u.pc = endpointBase owner.pc by rw [bases]; exact pc')
      exact (sockaddr_not_endpoint (pc.symm.trans atRight)).elim
  | endpoint pc live link stack checked source target shape child tail ih =>
    cases right with
    | done => exact (live (pos.trans (returns'.trans stops.symm))).elim
    | ordinary j _ fetch' =>
      have atRight := pos.trans (show u.pc = pcAt owner.pc j by rw [bases]; exact fetch'.2.1)
      exact (slot_not_endpoint (atRight.symm.trans pc)).elim
    | stub op' j fetch' =>
      have atRight := pos.trans (show u.pc = stubPC owner.pc op' j by rw [bases]; exact fetch'.2.1)
      exact (stub_not_endpoint (atRight.symm.trans pc)).elim
    | native op' _ pc' =>
      have atRight := pos.trans (show u.pc = api owner op' by rw [targets]; exact pc')
      exact (endpoint_not_api e (pc.symm.trans atRight)).elim
    | sockaddr pc' =>
      have atRight := pos.trans (show u.pc = sockaddrBase owner.pc by rw [bases]; exact pc')
      exact (sockaddr_not_endpoint (atRight.symm.trans pc)).elim
    | endpoint pc' _ link' _ checked' _ _ shape' child' tail' =>
      rw [same] at shape
      have retSlot := link
      rw [bases] at link
      have lr := link.trans link'.symm
      have pub : Discv5.ShellEndpoint.ARM64.SamePublic .windows _ _ :=
        public_name shape shape' pos lr
      have obs := ARM64.Windows.discv5_shell_endpoint.equal.publicTrace _ _ _ _ _ _ checked checked' pub child child'
      have out := (ARM64.Windows.discv5_shell_endpoint.equal.abi _ _ _ checked child).2.1
      have out' := (ARM64.Windows.discv5_shell_endpoint.equal.abi _ _ _ checked' child').2.1
      rw [obs, ih tail' (out.trans (lr.trans out'.symm)) eq
        (Or.inr (Or.inr ⟨_, out.trans retSlot⟩)) returns]

end Discv5.ShellOpen.ARM64.Windows
