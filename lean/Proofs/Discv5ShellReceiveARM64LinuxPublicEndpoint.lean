import Proofs.Discv5ShellReceiveARM64LinuxPublicTrap

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Span)

theorem Visible.subspan {h : Address → Prop} {p q : Address} {n k : Nat}
    (visible : Visible h p n) (span : Span p n q k) : Visible h q k := by
  intro i bounded
  obtain ⟨j, fit, eq⟩ := span i bounded
  rw [eq]
  exact visible j fit

private theorem endpoint_public_mirror {h : Address → Prop} {entry s t u : State}
    {trace : List Discv5.ShellSockaddr.ARM64.Observation}
    (checked : Discv5.ShellEndpoint.ARM64.Entry .linux entry)
    (run : Discv5.ShellEndpoint.ARM64.Completed .linux entry.pc (continuation entry) s trace t)
    (loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .linux entry.pc s.mem)
    (safe : ∀ o ∈ trace, Discv5.ShellEndpoint.ARM64.Granted entry o)
    (code : Visible h entry.pc 136)
    (input : Visible h (Discv5.ShellEndpoint.ARM64.input entry) 24)
    (same : PublicView h s u) :
    ∃ v, Discv5.ShellEndpoint.ARM64.Completed .linux entry.pc (continuation entry) u trace v ∧
      PublicView h t v := by
  induction run generalizing u with
  | returned atReturn =>
    exact ⟨u, .returned (same.pc.symm.trans atReturn), same⟩
  | @next current final rest ins live inside fetch steps ih =>
    have granted := safe (Discv5.ShellSockaddr.ARM64.observe ins current) (by simp)
    have kind := endpoint_site checked.codeValid loaded fetch granted
    have visible : Visible h current.pc 4 := by
      rw [← observe_pc ins current]
      exact code.subspan granted.1
    have fetched := (same.2.fetch _ visible).symm.trans fetch
    rw [same.pc] at fetched
    have next := supported_public (Discv5.ShellEndpoint.ARM64.program .linux entry.pc) _ _ ins same kind
      (fun a n read => input.subspan (granted.2.2.1 a n read).1)
    obtain ⟨v, tail, after⟩ := ih (endpoint_image_step checked loaded granted kind)
      (fun o member => safe o (by simp [member])) next
    refine ⟨v, ?_, after⟩
    rw [public_observation same ins]
    exact .next (by rw [same.replace]; exact live)
      (fun eq => inside (same.pc.trans eq)) fetched tail

theorem endpoint_public {h : Address → Prop} {s t u v : State} {trace other : List Discv5.ShellSockaddr.ARM64.Observation}
    (checked : Discv5.ShellEndpoint.ARM64.Entry .linux s)
    (left : Discv5.ShellEndpoint.ARM64.Completed .linux s.pc (continuation s) s trace t)
    (right : Discv5.ShellEndpoint.ARM64.Completed .linux u.pc (continuation u) u other v)
    (code : Visible h s.pc 136) (input : Visible h (Discv5.ShellEndpoint.ARM64.input s) 24)
    (same : PublicView h s u) :
    trace = other ∧ PublicView h t v := by
  have safe := (ARM64.Linux.discv5_shell_endpoint.equal.memorySafety s t trace checked left).1
  obtain ⟨w, mirrored, after⟩ := endpoint_public_mirror checked left checked.imageLoaded safe code input same
  rw [← same.pc, ← same.link] at right
  obtain ⟨rfl, eq⟩ := mirrored.unique right
  exact ⟨eq, after⟩

end Discv5.ShellReceive.ARM64.Linux
