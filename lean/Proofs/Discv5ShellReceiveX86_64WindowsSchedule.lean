import Proofs.Discv5ShellReceiveX86_64WindowsPublicReplay

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary WindowsWait
open Discv5.ShellNow.X86_64.Windows (Grants Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The environment supplies a precise clock sample, a bounded poll result,
and only the subsequent replies relevant to the selected branch. -/
inductive Schedule (socket : Socket)
  | timeout (first pollRegs confirmation : Completion)
  | pollError (first pollRegs errorRegs : Completion) (errno : UInt32)
      (valid : validError .windows errno) (flags : Option (BitVec 16))
  | receiveSuccess (first pollRegs receiveRegs : Completion)
      (flags : BitVec 16) (nonzero : flags ≠ 0) (c : ReceiveCompletion socket)
      (d : Datagram) (success : c.reply = .transferred d)
  | receiveError (first pollRegs receiveRegs errorRegs : Completion)
      (flags : BitVec 16) (nonzero : flags ≠ 0) (c : ReceiveCompletion socket)
      (errno : UInt32) (failure : c.lastError = some errno)

def Schedule.inputs (deadline : UInt64) {socket : Socket} : Schedule socket → List (Input socket)
  | .timeout first pollRegs confirmation =>
    .clock first :: .poll .timedOut pollRegs ::
      if firstInterval deadline first = 0 then [] else [.clock confirmation]
  | .pollError first pollRegs errorRegs errno valid flags =>
    [.clock first, .poll (.failed errno valid flags) pollRegs, .lastError errno errorRegs]
  | .receiveSuccess first pollRegs receiveRegs flags nonzero c _ _ =>
    [.clock first, .poll (.signaled flags nonzero) pollRegs, .receive c receiveRegs]
  | .receiveError first pollRegs receiveRegs errorRegs flags nonzero c errno _ =>
    [.clock first, .poll (.signaled flags nonzero) pollRegs, .receive c receiveRegs, .lastError errno errorRegs]

def Schedule.event (deadline : UInt64) {socket : Socket} : Schedule socket → Event
  | .timeout first _ confirmation =>
    .idle (if firstInterval deadline first = 0 ∨ deadline.toNat ≤
      (milliseconds (rawClock confirmation)).toNat then 0 else retryError)
  | .pollError _ _ _ errno _ _ => .idle (UInt64.ofNat errno.toNat)
  | .receiveSuccess _ _ _ _ _ c _ _ | .receiveError _ _ _ _ _ _ c _ _ =>
    received .windows (receiveRequest socket) c.reply

/-- The sender receipt must describe the native bytes at the recvfrom
boundary. This condition depends only on the environment's reply at that
boundary and does not assume a return, event image, or resource proof. -/
def Schedule.Valid {g : Grants} {api : APIs} {owner : Cpu} {socket : Socket} (schedule : Schedule socket) : Prop :=
  match schedule with
  | .receiveSuccess first pollRegs _ flags nonzero c _ _ =>
    ∀ call pre poll, Replay g api owner socket owner none pre
      [.clock first, .poll poll (.signaled flags nonzero) pollRegs] call none →
      call.rip = api.receive → receiveSenderValid call c
  | _ => True

def Schedule.Accepts {socket : Socket} (schedule : Schedule socket) (deadline : UInt64)
    (effects : List (Effect socket)) : Prop :=
  effects.map Effect.input = schedule.inputs deadline

theorem Schedule.refines {g api table owner socket deadline}
    (entry : Entry g api table socket deadline owner) (schedule : Schedule socket)
    (valid : schedule.Valid (g := g) (api := api) (owner := owner)) :
    ∃ effects, Refines g api owner socket deadline (schedule.event deadline) effects ∧
      schedule.Accepts deadline effects := by
  cases schedule with
  | timeout first pollRegs confirmation =>
    obtain ⟨poll, proof⟩ := refines_timeout entry first pollRegs confirmation
    refine ⟨_, proof, ?_⟩
    unfold Schedule.Accepts Schedule.inputs
    by_cases zero : firstInterval deadline first = 0 <;> simp [zero, Effect.input]
  | pollError first pollRegs errorRegs errno validCode flags =>
    obtain ⟨poll, proof⟩ := refines_poll_error entry first pollRegs errorRegs errno validCode flags
    exact ⟨_, proof, rfl⟩
  | receiveSuccess first pollRegs receiveRegs flags nonzero c d success =>
    obtain ⟨poll, call, ⟨pre, front, whereAt⟩, proof⟩ := refines_receive_success entry first pollRegs flags nonzero
    exact ⟨_, proof receiveRegs c d success (valid _ pre poll front whereAt), rfl⟩
  | receiveError first pollRegs receiveRegs errorRegs flags nonzero c errno failure =>
    obtain ⟨poll, recv, proof⟩ := refines_receive_error entry first pollRegs receiveRegs errorRegs flags nonzero c failure
    exact ⟨_, proof, rfl⟩

def Finished {g : Grants} {api : APIs} {owner : Cpu} {socket : Socket} (out : Cpu) (trace : List Trace)
    (effects : List (Effect socket)) : Prop :=
  ∃ final, Replay g api owner socket owner none trace effects out final ∧ out.rip = resume owner

theorem Schedule.valid_of_return {g api table owner socket deadline out trace effects}
    (entry : Entry g api table socket deadline owner) (schedule : Schedule socket)
    (inputs : schedule.Accepts deadline effects)
    (run : Finished (g := g) (api := api) (owner := owner) out trace effects) :
    schedule.Valid (g := g) (api := api) (owner := owner) := by
  cases schedule <;> try trivial
  rename_i first pollRegs receiveRegs flags nonzero completion datagram success
  intro call pre poll front whereAt
  obtain ⟨final, replay, returned⟩ := run
  have same : effects.map Effect.input =
      ([.clock first, .poll poll (.signaled flags nonzero) pollRegs] : List (Effect socket)).map Effect.input ++
        [.receive completion receiveRegs] := inputs
  obtain ⟨_, _, _, _, remaining, tail⟩ := front.extend entry replay same returned
  cases tail with
  | done => cases remaining
  | instruction site _ _ _ loc =>
    exact False.elim (instruction_api entry site (by rw [← loc, whereAt]; simp))
  | clock _ atClock =>
    exact False.elim (child_not_api entry (child_start owner).1 (by rw [← atClock, whereAt]; simp))
  | endpoint atEndpoint =>
    exact False.elim (child_not_api entry (child_start owner).2 (by rw [← atEndpoint, whereAt]; simp))
  | poll => simp [Effect.input] at remaining
  | receive _ _ _ _ _ _ _ _ sender =>
    simp only [List.map_cons, List.cons.injEq, Effect.input, Input.receive.injEq] at remaining
    obtain ⟨⟨rfl, _⟩, _⟩ := remaining
    exact sender

theorem Schedule.correct {g api table owner socket deadline out trace effects}
    (entry : Entry g api table socket deadline owner) (schedule : Schedule socket)
    (valid : schedule.Valid (g := g) (api := api) (owner := owner))
    (inputs : schedule.Accepts deadline effects)
    (run : Finished (g := g) (api := api) (owner := owner) out trace effects) :
    ∃ receipts, Exchange socket deadline effects receipts ∧
      Execution socket deadline .firstClock receipts (.returned (schedule.event deadline)) ∧
      Returned owner out ∧ EventImage owner out (schedule.event deadline) ∧
      Owns table socket ∧ effects.length ≤ 4 ∧
      (schedule.event deadline = .idle 0 → SamplesDeadline deadline receipts) := by
  obtain ⟨final, actual, reached⟩ := run
  obtain ⟨expected, refined, accepted⟩ := schedule.refines entry valid
  obtain ⟨receipts, exchange, reference, ret, image, _, owns, bound, zero⟩ :=
    refined.finished entry actual reached (inputs.trans accepted.symm)
  exact ⟨receipts, exchange, reference, ret, image, owns, bound, zero⟩

end Discv5.ShellReceive.X86_64.Windows
