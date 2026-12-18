import Requirements.Discv5ShellOpenOwnership

namespace Discv5.ShellOpen

open Discv5.ShellSockaddr (SockaddrABI UDPEndpoint)
open Discv5.ShellClose.Linux (Word Socket closed)
open Discv5.ShellClose.Windows (Lifecycle Context Completion ResourceState)
open Discv5.ENREndpoint (Endpoint)

variable {abi : SockaddrABI} {e : UDPEndpoint} {owner : Nat} {r : ResourceState}
  {q : Replies} {h : Socket} {err : Word} {s t : Lease} {p : Plan} {n m : Nat}

theorem Safe.weaken (proof : Safe abi e r s n p) (le : n ≤ m) : Safe abi e r s m p :=
  ⟨proof.issued, Nat.le_trans proof.bounded le⟩

theorem Safe.call {op : Effect} (dispatch : Authorized abi e r s op t)
    (remaining : Safe abi e r t n p) (le : callCost op + n ≤ m) :
    Safe abi e r s m (issue op p) := by
  obtain ⟨u, steps, publish⟩ := remaining.issued
  refine ⟨⟨u, .step dispatch steps, publish⟩, ?_⟩
  exact Nat.le_trans (Nat.add_le_add_left remaining.bounded (callCost op)) le

private theorem positive {code : UInt32} (valid : Discv5.ShellReceive.validError abi code) :
    errorWord code ≠ 0 := by
  have pos := valid.1
  intro bad
  have zero := congrArg BitVec.toNat bad
  simp [errorWord] at zero
  omega

private theorem failed (nz : err ≠ 0) :
    Safe abi e r .vacant n (failure err) :=
  ⟨⟨_, .nil _, .failed _ nz⟩, Nat.zero_le _⟩

private theorem startupSafe (nz : err ≠ 0) :
    Safe abi e r (beforeSocket abi) 1 (dropStartup abi q err) := by
  unfold dropStartup beforeSocket
  split
  · rename_i win
    apply Safe.call (.cleanup _ win) (n := 0) _ (of_decide_eq_true rfl)
    unfold afterCleanup Discv5.ShellClose.Windows.cleanupOutcome
    split
    · exact failed nz
    · exact ⟨⟨_, .nil _, .unresolvedStartup _ _ win nz⟩, Nat.le_refl 0⟩
  · exact failed nz

private theorem rollbackSafe {code : UInt32} (env : Ready abi e owner r q)
    (fresh : Fresh abi r h) (valid : Discv5.ShellReceive.validError abi code) :
    Safe abi e r (.live h) 2 (rollback abi q h code) := by
  unfold rollback
  apply Safe.call (.close h q.close env.detach) (n := 1) _ (of_decide_eq_true rfl)
  unfold afterClose
  split
  · rename_i condition
    exact ⟨⟨_, .nil _, .unresolvedSocket h _ _ (Bool.and_eq_true_iff.mp condition).1
      fresh (positive valid)⟩, Nat.zero_le _⟩
  · exact startupSafe (positive valid)

private theorem inspectSafe (env : Ready abi e owner r q) (fresh : Fresh abi r h) :
    Safe abi e r (.live h) 4 (inspectName abi q h) := by
  have valid := env.name
  unfold inspectName
  cases reply : q.name with
  | error code =>
    rw [reply] at valid
    exact Safe.call (.name _ _) (rollbackSafe env fresh valid) (of_decide_eq_true rfl)
  | ok addr =>
    rw [reply] at valid
    exact Safe.call (.name _ _) (n := 0)
      ⟨⟨_, .nil _, .opened _ _ fresh valid⟩, Nat.le_refl 0⟩ (of_decide_eq_true rfl)

private theorem bindSafe (env : Ready abi e owner r q) (fresh : Fresh abi r h) :
    Safe abi e r (.live h) 5 (bindSocket abi e q h) := by
  have valid := env.bind
  unfold bindSocket
  cases reply : q.bind with
  | error code =>
    rw [reply] at valid
    exact Safe.call (.bind _ _) (rollbackSafe env fresh valid) (of_decide_eq_true rfl)
  | ok u => cases u; exact Safe.call (.bind _ _) (inspectSafe env fresh) (of_decide_eq_true rfl)

private theorem modeSafe (env : Ready abi e owner r q) (fresh : Fresh abi r h) :
    Safe abi e r (.live h) 6 (setMode abi e q h) := by
  unfold setMode
  split
  · rename_i win
    have valid := env.nonblocking win
    cases reply : q.nonblocking with
    | error code =>
      rw [reply] at valid
      exact Safe.call (.mode _ _ win) (rollbackSafe env fresh valid) (of_decide_eq_true rfl)
    | ok u => cases u; exact Safe.call (.mode _ _ win) (bindSafe env fresh) (of_decide_eq_true rfl)
  · exact (bindSafe env fresh).weaken (of_decide_eq_true rfl)

private theorem familySafe (env : Ready abi e owner r q) (fresh : Fresh abi r h) :
    Safe abi e r (.live h) 7 (setFamily abi e q h) := by
  unfold setFamily
  split
  · rename_i ipv6
    have valid := env.dual
    cases reply : q.dual with
    | error code =>
      rw [reply] at valid
      exact Safe.call (.dual _ _ ipv6) (rollbackSafe env fresh valid) (of_decide_eq_true rfl)
    | ok u => cases u; exact Safe.call (.dual _ _ ipv6) (modeSafe env fresh) (of_decide_eq_true rfl)
  · exact (modeSafe env fresh).weaken (of_decide_eq_true rfl)

private theorem acquireSafe (env : Ready abi e owner r q) :
    Safe abi e r (beforeSocket abi) 8 (acquire abi e q) := by
  have valid := env.socket
  unfold acquire
  cases reply : q.socket with
  | error code =>
    rw [reply] at valid
    exact Safe.call (.denied _) (startupSafe (positive (abi := abi) (code := code) valid)) (of_decide_eq_true rfl)
  | ok sock =>
    rw [reply] at valid
    exact Safe.call (.acquired _ valid) (familySafe env valid) (of_decide_eq_true rfl)

theorem referenceSafe (env : Ready abi e owner r q) :
    Safe abi e r .vacant 9 (reference abi e q) := by
  have setup := acquireSafe env
  unfold reference
  split
  · rename_i win
    have valid := env.startup win
    rw [beforeSocket, if_pos win] at setup
    cases reply : q.startup with
    | error code =>
      rw [reply] at valid
      exact Safe.call (.startupFailed _ win) (n := 0)
        (failed (positive (abi := abi) (code := code) valid)) (of_decide_eq_true rfl)
    | ok version =>
      apply Safe.call (.startupOk _ win) (n := 8) _ (of_decide_eq_true rfl)
      by_cases versionOk : version = 0x202
      · simpa only [if_pos versionOk] using setup
      · have cleanup := startupSafe (abi := abi) (q := q) (e := e) (r := r)
          (err := 10092) (of_decide_eq_true rfl)
        rw [beforeSocket, if_pos win] at cleanup
        simpa only [if_neg versionOk] using cleanup.weaken (m := 8) (by decide)
  · rename_i posix
    rw [beforeSocket, if_neg posix] at setup
    split
    · rename_i mac
      exact Safe.call (.errnoAddress mac) setup (of_decide_eq_true rfl)
    · exact setup.weaken (by decide)

end Discv5.ShellOpen
