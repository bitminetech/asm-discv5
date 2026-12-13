import ImportedProofs.Secp256k1Verify.X86_64.PublicAccepted

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    have align : c.cpu.rip.toNat % 8 = 0 := c.placement.symm ▸ c.imageAlignment
    obtain ⟨out, events, run, result, cost, first, access⟩ :=
      c.entry.scheduled_result c.rights c.constants c.fields align env 0
    rw [c.placement] at run
    exact ⟨out,events,⟨run,result.pc,first⟩,cost,result,
      fun e he act ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    have alignA : a.cpu.rip.toNat % 8 = 0 := a.placement.symm ▸ a.imageAlignment
    have alignB : b.cpu.rip.toNat % 8 = 0 := b.placement.symm ▸ b.imageAlignment
    obtain ⟨events,u,v,p,q,retA,retB⟩ :=
      same.serial a.entry b.entry a.rights b.rights a.constants b.constants a.fields b.fields alignA alignB
    obtain ⟨m,left,_⟩ := p.scheduled envA a.rights a.entry.code_within 0 a.cpu.mem (KeepsBorrowed.refl _ _)
    obtain ⟨n,right,_⟩ := q.scheduled envB b.rights b.entry.code_within 0 b.cpu.mem (KeepsBorrowed.refl _ _)
    refine ⟨{u with mem := m},{v with mem := n},events,events.length,
      ⟨⟨?_,retA,a.entry.before_return p⟩,rfl⟩,⟨⟨?_,retB,b.entry.before_return q⟩,rfl⟩⟩
    · simpa only [← a.placement] using left
    · simpa only [← b.placement] using right
  · intro _ _ _ _ _ _ _ checked
    exact checked.1

end Discv5.Imported.Secp256k1Verify.X86_64

namespace X86_64.crypto_secp256k1_verify

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1Verify.X86_64.baseline_equal

end X86_64.crypto_secp256k1_verify
