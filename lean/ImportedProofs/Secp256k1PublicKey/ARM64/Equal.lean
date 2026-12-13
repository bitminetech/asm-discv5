import ImportedProofs.Secp256k1PublicKey.ARM64.Specification

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline

private theorem outcome_preserves_input {base : Addr} {call : Invocation base} {out answer}
    (h : ScheduledOutcome (cpuCallScope base call.state.cpu) call.state out answer) : outcome call out := by
  refine ⟨⟨_, h⟩, ?_⟩
  intro p input
  exact h.readOnly p (.inl (.inl input)) (fun changed =>
    changed.elim (fun stack => call.keyStack p ⟨stack, input⟩)
      (fun output => call.keyOutput p ⟨output, input⟩))

theorem baseline_equal (profile : Platform) : Stateless.Equal (specification profile).requirements := by
  refine (specification profile).equal ?_ ?_ (fun _ => ()) (fun ran => ran.1)
  · intro base call env
    have control : DispatchPublic call.state.cpu call.state.cpu := ⟨⟨rfl, rfl, fun _ _ => rfl⟩, Iff.rfl⟩
    obtain ⟨events, out, _, _, _, ran, _, count, result, _, first, accesses, _⟩ :=
      callable env env call.resources call.resources control rfl call.pc 0 0
    refine ⟨out, events, ⟨ran, first⟩, count, outcome_preserves_input result, ?_⟩
    intro e member event seen
    exact (List.mem_singleton.mp seen).symm ▸ accesses e member
  · intro base a b envA envB same _
    obtain ⟨events, outA, outB, _, _, runA, runB, _, _, _, first, _, _⟩ :=
      callable envA envB a.resources b.resources same.control same.link a.pc 0 0
    exact ⟨outA, outB, events, events.length, ⟨⟨runA, first⟩, rfl⟩,
      ⟨⟨runB, fun e seen => same.link ▸ first e seen⟩, rfl⟩⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64

namespace ARM64.crypto_secp256k1_public_key

open Crypto.Baseline
open Discv5.Imported.Secp256k1PublicKey.ARM64

theorem equal_linux : Stateless.Equal linuxRequirements := baseline_equal .linux
theorem equal_windows : Stateless.Equal windowsRequirements := baseline_equal .windows
theorem equal_macos : Stateless.Equal macosRequirements := baseline_equal .macos

end ARM64.crypto_secp256k1_public_key
