import ImportedProofs.Secp256k1Verify.RISCV64.ScalarChain
import ImportedProofs.Secp256k1Verify.RISCV64.PublicInverse

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem ProductTrace.public {s t u v : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    {site : Site} (mul : site.child = .mul) {x y : List (List Access)}
    (a : ProductTrace s u site x) (b : ProductTrace t v site y) : x = y := by
  rw [a.exactTrace,b.exactTrace]
  exact site.mul_trace_public mul a.pc (by rw [b.pc,pc]) (by rw [a.sp,b.sp,sp])
    (by rw [a.orderPtr,b.orderPtr,pc])

private theorem InversePrefixTrace.public {s t u v : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    {x y : List (List Access)} (a : InversePrefixTrace s u x) (b : InversePrefixTrace t v y) : x = y := by
  obtain ⟨_,_,_,first,second,rfl⟩ := a
  obtain ⟨_,_,_,other,remaining,rfl⟩ := b
  rw [first.public pc sp rfl other,second.public pc sp remaining]

theorem TripleProductTrace.public {s t u v : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    {i j k : Site} (hi : i.child = .mul) (hj : j.child = .mul) (hk : k.child = .mul)
    {x y : List (List Access)} (a : TripleProductTrace s u i j k x) (b : TripleProductTrace t v i j k y) :
    x = y := by
  obtain ⟨_,_,_,_,_,a₁,a₂,a₃,rfl⟩ := a
  obtain ⟨_,_,_,_,_,b₁,b₂,b₃,rfl⟩ := b
  rw [a₁.public pc sp hi b₁,a₂.public pc sp hj b₂,a₃.public pc sp hk b₃]

theorem ScalarsTrace.public {s t u v : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    {x y : List (List Access)} (a : ScalarsTrace s u x) (b : ScalarsTrace t v y) : x = y := by
  obtain ⟨_,_,_,_,_,a₁,a₂,a₃,rfl⟩ := a
  obtain ⟨_,_,_,_,_,b₁,b₂,b₃,rfl⟩ := b
  rw [a₁.public pc sp b₁,a₂.public pc sp rfl rfl rfl b₂,a₃.public pc sp rfl rfl rfl b₃]

end Discv5.Imported.Secp256k1Verify.RISCV64
