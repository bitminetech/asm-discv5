import Proofs.Discv5ShellOpenARM64WindowsSites

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)


theorem Replay.unique {owner s t u : State} {c : Environment} {ep : UDPEndpoint}
    {trace other : List Observation} {effects actual : List Receipt} {old last final : Option UInt32}
    (e : Entry ep owner) (left : Replay owner c s trace effects t old last)
    (right : Replay owner c s other actual u old final)
    (ret : t.pc = continuation owner) (ret' : u.pc = continuation owner) :
    u = t ∧ other = trace ∧ actual = effects := by
  induction left generalizing u other actual final with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl, rfl⟩
    | ordinary _ _ _ live | stub _ _ _ live | native _ _ _ live | sockaddr _ live | endpoint _ live =>
      exact (live ret).elim
  | ordinary i instr fetched live _ _ step tail ih =>
    cases right with
    | done => exact (live ret').elim
    | ordinary i' instr' fetched' _ _ _ step' tail' =>
      obtain rfl := pc_unique owner.pc (fetched.2.1.symm.trans fetched'.2.1)
      obtain rfl := Option.some.inj (fetched.2.2.2.symm.trans fetched'.2.2.2)
      rw [step] at step'
      obtain rfl := step'
      obtain ⟨same, rfl, rfl⟩ := ih tail' ret ret'
      exact ⟨same, rfl, rfl⟩
    | stub _ _ fetched' => exact (slot_not_stub (fetched.2.1.symm.trans fetched'.2.1)).elim
    | native _ _ atPC' => exact (slot_not_api e (fetched.2.1.symm.trans atPC')).elim
    | sockaddr atPC' => exact (slot_not_sockaddr (fetched.2.1.symm.trans atPC')).elim
    | endpoint atPC' => exact (slot_not_endpoint (fetched.2.1.symm.trans atPC')).elim
  | stub op i fetched live _ step tail ih =>
    cases right with
    | done => exact (live ret').elim
    | ordinary _ _ fetched' => exact (slot_not_stub (fetched'.2.1.symm.trans fetched.2.1)).elim
    | stub op' i' fetched' _ _ step' tail' =>
      obtain ⟨rfl, rfl⟩ := stub_unique (fetched.2.1.symm.trans fetched'.2.1)
      rw [step] at step'
      obtain rfl := step'
      obtain ⟨same, rfl, rfl⟩ := ih tail' ret ret'
      exact ⟨same, rfl, rfl⟩
    | native _ _ atPC' => exact (stub_not_api e (fetched.2.1.symm.trans atPC')).elim
    | sockaddr atPC' => exact (stub_not_sockaddr (fetched.2.1.symm.trans atPC')).elim
    | endpoint atPC' => exact (stub_not_endpoint (fetched.2.1.symm.trans atPC')).elim
  | native op _ atPC live _ _ _ _ tail ih =>
    cases right with
    | done => exact (live ret').elim
    | ordinary _ _ fetched' => exact (slot_not_api e (fetched'.2.1.symm.trans atPC)).elim
    | stub _ _ fetched' => exact (stub_not_api e (fetched'.2.1.symm.trans atPC)).elim
    | native op' _ atPC' _ _ _ _ _ tail' =>
      obtain rfl := e.distinct op op' (atPC.symm.trans atPC')
      obtain ⟨same, rfl, rfl⟩ := ih tail' ret ret'
      exact ⟨same, rfl, rfl⟩
    | sockaddr atPC' => exact (sockaddr_not_api e (atPC'.symm.trans atPC)).elim
    | endpoint atPC' => exact (endpoint_not_api e (atPC'.symm.trans atPC)).elim
  | sockaddr atPC live _ _ _ _ _ child tail ih =>
    cases right with
    | done => exact (live ret').elim
    | ordinary _ _ fetched' => exact (slot_not_sockaddr (fetched'.2.1.symm.trans atPC)).elim
    | stub _ _ fetched' => exact (stub_not_sockaddr (fetched'.2.1.symm.trans atPC)).elim
    | native _ _ atPC' => exact (sockaddr_not_api e (atPC.symm.trans atPC')).elim
    | sockaddr atPC' _ _ _ _ _ _ child' tail' =>
      obtain ⟨stateEQ, traceEQ⟩ := child.unique child'
      rw [← stateEQ] at tail'
      obtain ⟨same, rfl, rfl⟩ := ih tail' ret ret'
      exact ⟨same, by rw [traceEQ], rfl⟩
    | endpoint atPC' => exact (sockaddr_not_endpoint (atPC.symm.trans atPC')).elim
  | endpoint atPC live _ _ _ _ _ child tail ih =>
    cases right with
    | done => exact (live ret').elim
    | ordinary _ _ fetched' => exact (slot_not_endpoint (fetched'.2.1.symm.trans atPC)).elim
    | stub _ _ fetched' => exact (stub_not_endpoint (fetched'.2.1.symm.trans atPC)).elim
    | native _ _ atPC' => exact (endpoint_not_api e (atPC.symm.trans atPC')).elim
    | sockaddr atPC' => exact (sockaddr_not_endpoint (atPC'.symm.trans atPC)).elim
    | endpoint atPC' _ _ _ _ _ _ child' tail' =>
      obtain ⟨stateEQ, traceEQ⟩ := child.unique child'
      rw [← stateEQ] at tail'
      obtain ⟨same, rfl, rfl⟩ := ih tail' ret ret'
      exact ⟨same, by rw [traceEQ], rfl⟩

theorem Finished.unique {s t u : State} {trace other : List Observation} {effects actual : List Receipt}
    {c : Environment} {ep : UDPEndpoint} (e : Entry ep s)
    (first : Finished s c t trace effects) (second : Finished s c u other actual) :
    u = t ∧ other = trace ∧ actual = effects := by
  obtain ⟨⟨_, left⟩, ret⟩ := first
  obtain ⟨⟨_, right⟩, ret'⟩ := second
  exact left.unique e right ret ret'

end Discv5.ShellOpen.ARM64.Windows
