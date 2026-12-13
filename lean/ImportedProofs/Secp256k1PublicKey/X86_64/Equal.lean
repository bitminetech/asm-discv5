import ImportedProofs.Secp256k1PublicKey.X86_64.Specification

set_option maxRecDepth 12000

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open Crypto.Baseline

theorem baseline_equal (profile : Platform) : Stateless.Equal (specification profile).requirements := by
  refine (specification profile).equal ?_ ?_ (fun _ => ()) (fun ran => ran.1)
  · intro base call env
    have same : PublicEntry call.state call.state := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨events, out, _, answer, _, ran, _, count, result, _⟩ :=
      callable env env call.resources call.resources same Iff.rfl 0 0
    refine ⟨out, events, ⟨ran.schedule, ran.first⟩, count, ⟨⟨answer, result⟩, ran.platform, ran.readOnly, ?_⟩, ?_⟩
    · intro p key
      apply ran.readOnly p (.inl (.inl key))
      intro written
      rcases call.resources.schedule.rights.write p written with stack | dst
      · exact call.keyStack p ⟨stack, key⟩
      · exact call.keyOutput p ⟨dst, key⟩
    · intro e member event seen
      exact (List.mem_singleton.mp seen).symm ▸ ran.accesses e member
  · intro base s t envS envT same _
    obtain ⟨events, outS, outT, _, _, ranS, ranT, _, _, _⟩ :=
      callable envS envT s.resources t.resources same.control same.validity 0 0
    exact ⟨outS, outT, events, events.length, ⟨⟨ranS.schedule, ranS.first⟩, rfl⟩,
      ⟨⟨ranT.schedule, ranT.first⟩, rfl⟩⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64

namespace X86_64.crypto_secp256k1_public_key

open Crypto.Baseline
open Discv5.Imported.Secp256k1PublicKey.X86_64

theorem equal_linux : Stateless.Equal linuxRequirements := baseline_equal .linux
theorem equal_windows : Stateless.Equal windowsRequirements := baseline_equal .windows
theorem equal_macos : Stateless.Equal macosRequirements := baseline_equal .macos

end X86_64.crypto_secp256k1_public_key
