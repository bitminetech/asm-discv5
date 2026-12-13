import ImportedProofs.Secp256k1Verify.X86_64.ScalarChain
import ImportedProofs.Secp256k1Verify.X86_64.PublicInverse

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem ProductTrace.public {s t u v : Cpu} {auth : Authority} (h : Entry s auth)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    {site : Site} (mul : site.child = .mul) {x y : List Event}
    (a : ProductTrace s u site x) (b : ProductTrace t v site y) : x = y := by
  rw [a.exactTrace,b.exactTrace]
  exact site.mul_trace_public mul a.pc (by rw [b.pc,pc]) (by rw [a.sp,b.sp,sp])
    (by rw [a.orderPtr,b.orderPtr,pc]) (h.near _ (by cases site <;> decide)) a.live b.live a.inputs b.inputs

private theorem InversePrefixTrace.public {s t u v : Cpu} {auth : Authority} (h : Entry s auth)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    {x y : List Event} (a : InversePrefixTrace s u x) (b : InversePrefixTrace t v y) : x = y := by
  obtain ⟨_,_,_,first,second,rfl⟩ := a
  obtain ⟨_,_,_,other,remaining,rfl⟩ := b
  rw [first.public h pc sp rfl other,second.public h pc sp remaining]

theorem TripleProductTrace.public {s t u v : Cpu} {auth : Authority} (h : Entry s auth)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    {i j k : Site} (hi : i.child = .mul) (hj : j.child = .mul) (hk : k.child = .mul)
    {x y : List Event} (a : TripleProductTrace s u i j k x) (b : TripleProductTrace t v i j k y) :
    x = y := by
  obtain ⟨_,_,_,_,_,a₁,a₂,a₃,rfl⟩ := a
  obtain ⟨_,_,_,_,_,b₁,b₂,b₃,rfl⟩ := b
  rw [a₁.public h pc sp hi b₁,a₂.public h pc sp hj b₂,a₃.public h pc sp hk b₃]

theorem ScalarsTrace.public {s t u v : Cpu} {auth : Authority} (h : Entry s auth)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    {x y : List Event} (a : ScalarsTrace s u x) (b : ScalarsTrace t v y) : x = y := by
  obtain ⟨_,_,_,_,_,a₁,a₂,a₃,rfl⟩ := a
  obtain ⟨_,_,_,_,_,b₁,b₂,b₃,rfl⟩ := b
  rw [a₁.public h pc sp b₁,a₂.public h pc sp rfl rfl rfl b₂,a₃.public h pc sp rfl rfl rfl b₃]

end Discv5.Imported.Secp256k1Verify.X86_64
