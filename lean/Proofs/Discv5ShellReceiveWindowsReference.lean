import Reference.Discv5ShellReceiveWindowsWait

namespace Discv5.ShellReceive.WindowsWait

abbrev Receipt := Sigma Result

inductive Execution (socket : Socket) (deadline : UInt64) :
    Phase → List Receipt → Phase → Prop
  | done (phase : Phase) : Execution socket deadline phase [] phase
  | next {before middle after : Phase} {op : Operation} {outcome : Result op} {tail : List Receipt}
      (retired : Step socket deadline before op outcome middle)
      (later : Execution socket deadline middle tail after) :
    Execution socket deadline before (⟨op, outcome⟩ :: tail) after

theorem Execution.bounded {socket deadline before receipts after}
    (execution : Execution socket deadline before receipts after) :
    receipts.length + after.rank ≤ before.rank := by
  induction execution with
  | done => simp
  | next retired _ ih =>
      have step := step_decreases retired
      simp only [List.length_cons]
      omega

theorem receiptBound {socket deadline receipts after}
    (execution : Execution socket deadline .firstClock receipts after) :
    receipts.length ≤ 4 := by
  have bound := execution.bounded
  change receipts.length + after.rank ≤ 4 at bound
  omega

def SamplesDeadline (deadline : UInt64) (receipts : List Receipt) : Prop :=
  ∃ raw : UInt64, ⟨Operation.clock, Result.clock raw⟩ ∈ receipts ∧
    deadline.toNat ≤ (milliseconds raw).toNat

private theorem receiveError_nonzero {socket : Socket} {r : ReceiveReply} {e : UInt32}
    (valid : validError .windows e) :
    (received .windows ⟨socket, packetCapacity, senderCapacity⟩ r) =
    .idle (UInt64.ofNat e.toNat) → UInt64.ofNat e.toNat ≠ 0 := by
  intro _ zero
  have eq := congrArg UInt64.toNat zero
  simp at eq
  exact Nat.ne_of_gt valid.1 eq

private theorem Step.idleZero {socket deadline before op result}
    (step : Step socket deadline before op result (.returned (.idle 0))) :
    (∃ first : UInt64, before = .waiting first ∧ deadline.toNat ≤ first.toNat) ∨
    (∃ raw : UInt64, (⟨op, result⟩ : Receipt) = ⟨Operation.clock, Result.clock raw⟩ ∧
      deadline.toNat ≤ (milliseconds raw).toNat) := by
  generalize target : Phase.returned (.idle 0) = after at step
  cases step with
  | due arrived => exact Or.inl ⟨_, rfl, arrived⟩
  | confirm raw =>
      by_cases due : deadline.toNat ≤ (milliseconds raw).toNat
      · exact Or.inr ⟨raw, rfl, due⟩
      · simp [due, retryError] at target
  | transferred dg fits =>
      simp only [received] at target
      split at target
      · cases target
      · cases target
  | lastPollError errno valid =>
      have eq : (0 : UInt64) = UInt64.ofNat errno.toNat :=
        Event.idle.inj (Phase.returned.inj target)
      have encoded := congrArg UInt64.toNat eq
      simp at encoded
      exact False.elim (Nat.ne_of_gt valid.1 encoded.symm)
  | lastReceiveError reply errno valid consistent =>
      have zero : UInt64.ofNat errno.toNat = 0 :=
        (Event.idle.inj (Phase.returned.inj target)).symm
      exact False.elim (receiveError_nonzero valid consistent zero)
  | _ => cases target

theorem idleZeroConfirmed {socket deadline receipts}
    (execution : Execution socket deadline .firstClock receipts (.returned (.idle 0))) :
    SamplesDeadline deadline receipts := by
  generalize entry : Phase.firstClock = initial at execution
  generalize ret : Phase.returned (.idle 0) = final at execution
  induction execution with
  | done phase =>
      cases entry
      cases ret
  | @next before middle after op outcome tail first rest ih =>
      subst before
      cases first with
      | first raw =>
          cases rest with
          | done => cases ret
          | @next _ _ _ op2 result2 later poll cont =>
              cases cont with
              | done =>
                  subst after
                  obtain found | seen := poll.idleZero
                  · obtain ⟨first, inj, due⟩ := found
                    cases inj
                    exact ⟨raw, by simp, due⟩
                  · obtain ⟨raw2, eq, due⟩ := seen
                    exact ⟨raw2, by simp [eq], due⟩
              | @next _ _ _ op3 result3 last next remaining =>
                  cases remaining with
                  | done =>
                      subst after
                      obtain found | seen := next.idleZero
                      · obtain ⟨_, impossible, _⟩ := found
                        cases poll <;> cases impossible
                      · obtain ⟨again, eq, due⟩ := seen
                        exact ⟨again, by simp [eq], due⟩
                  | @next _ _ _ op4 result4 excess lastStep extra =>
                      cases extra with
                      | done =>
                          subst after
                          obtain found | seen := lastStep.idleZero
                          · obtain ⟨_, impossible, _⟩ := found
                            cases next <;> cases impossible <;> cases poll
                          · obtain ⟨again, eq, due⟩ := seen
                            exact ⟨again, by simp [eq], due⟩
                      | next extraStep extraTail =>
                          have impossible := receiptBound (Execution.next (.first raw)
                            (.next poll (.next next (.next lastStep (.next extraStep extraTail)))))
                          simp at impossible

end Discv5.ShellReceive.WindowsWait
