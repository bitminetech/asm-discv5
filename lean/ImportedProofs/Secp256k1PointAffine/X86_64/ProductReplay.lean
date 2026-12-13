import ImportedProofs.Secp256k1PointAffine.X86_64.ProductEntry

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModMul.X86_64 (CallGrants InputValues)

def ProductSite.out (site : ProductSite) (s : Cpu) : Cpu :=
  execute Crypto.P256.ModMul.X86_64.code (site.callee s)

def ProductSite.trace (site : ProductSite) (s : Cpu) : List Event :=
  (publicEvents site.prepare s ++ [((site.ready s).rip, site.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]) ++
    Crypto.P256.ModMul.X86_64.observe Crypto.P256.ModMul.X86_64.code (site.callee s)

theorem ProductSite.linked {base : Val} {s : Cpu} {a : Authority} (site : ProductSite)
    (prepared : ProductPrepared site base s (site.ready s))
    (called : ProductCalled site base s (site.callee s))
    (pc : s.rip = base + BitVec.ofNat 64 site.startOffset)
    (wrap : loaded instructions base s)
    (mul : loaded Crypto.P256.ModMul.X86_64.instructions (mulBase base) s)
    (wr : CodeAuthority instructions base a)
    (mr : CodeAuthority Crypto.P256.ModMul.X86_64.instructions (mulBase base) a)
    (slot : DataPermitted a ⟨true, s.regs.get .rsp - 8#64, 8⟩)
    (inputs : InputValues (site.callee s)) (grants : CallGrants a (site.callee s))
    (returns : (site.out s).ms = none) :
    LinkedReplay (familyAt base) a s (site.trace s) (site.out s) := by
  have prep := fragment_replay site.prepare_checked pc wrap wr (site.prepare_grants a s) prepared.live
  have slot' : DataPermitted a ⟨true, (site.ready s).regs.get .rsp - 8#64, 8⟩ := by
    rw [prepared.stack]
    exact slot
  have bound : site.branchOffset < 2 ^ 64 := by cases site <;> decide
  have fit : site.branchOffset + 5 ≤ 176 := by cases site <;> decide
  have transfer := call_replay prepared.pc (prep.keeps_code wr wrap) wr prepared.live bound fit site.decoded slot'
  have prefixRun : LinkedReplay (familyAt base) a s
      (publicEvents site.prepare s ++ [((site.ready s).rip, site.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])])
      (site.callee s) := by
    rw [prepared.stack] at transfer
    exact prep.append transfer
  have offsetZero : (site.callee s).rip = mulBase base + BitVec.ofNat 64 0 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using called.pc
  have checked := Crypto.P256.ModMul.X86_64.call_grants called.pc inputs grants
  have context : Crypto.Poly1305.X86_64.CodeAuthority Crypto.P256.ModMul.X86_64.instructions (mulBase base) a :=
    ⟨mr.code, mr.separate⟩
  obtain ⟨events, result⟩ := Crypto.P256.ModMul.X86_64.fragment_replay
    Crypto.P256.ModMul.X86_64.image_checked offsetZero (prefixRun.keeps_code mr mul) context checked returns
  have observed := result.observes
  have sameBase : mulBase base = powBase base + BitVec.ofNat 64 Crypto.P256.ModPow.X86_64.multiplierOffset := by
    unfold mulBase powBase
    rw [BitVec.add_assoc]
    rfl
  rw [sameBase] at result
  have child := Crypto.P256.ModPow.X86_64.lift_product_replay (base := powBase base) result
  rw [observed] at child
  exact prefixRun.append (lift_child child ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩)

end Discv5.Imported.Secp256k1PointAffine.X86_64
