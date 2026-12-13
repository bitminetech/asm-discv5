import ImportedProofs.Secp256k1PointAffine.X86_64.EntryPublic
import Proofs.P256ModPow.X86PublicCall

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.P256.ModPow.X86_64 (checkForm linear Invocation initialExp returnSlot)
open Crypto.P256.ModMul.X86_64 (PublicPointers InputValues)

private theorem prepare_plain (site : ProductSite) :
    ∀ i ∈ site.prepare, checkForm i = true ∧ linear i = true ∧ ∀ u, localAccesses u i = some [] := by
  cases site <;> intro i member <;>
    simp only [ProductSite.prepare, List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩

theorem ProductContext.stack_public {s t u v : Cpu} (same : PublicInputs s t)
    (a : ProductContext s u) (b : ProductContext t v) :
    u.regs.get .rsp = v.regs.get .rsp :=
  a.stack.trans ((congrArg (· - 120#64) same.stack).trans b.stack.symm)

private theorem input_values {s u : Cpu} {a : Authority} {site : ProductSite}
    (h : WrapperEntry s a) (common : ProductCommon s u)
    (enter : ProductCalled site s.rip u (site.callee u)) : InputValues (site.callee u) := by
  have vals := enter.values common.ctx h
  refine ⟨enter.live, ?_, ?_⟩
  · rw [vals.modulus, vals.inverse, common.field h, common.n0 h]
    exact record_inverse
  · rw [vals.modulus, vals.right, common.field h]
    exact common.right_reduced site

theorem ProductSite.public_trace {s t u v : Cpu} {a b : Authority}
    (site : ProductSite) (hs : WrapperEntry s a) (ht : WrapperEntry t b) (same : PublicInputs s t)
    (beforeS : ProductCommon s u) (beforeT : ProductCommon t v)
    (pu : u.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (pv : v.rip = t.rip + BitVec.ofNat 64 site.startOffset) :
    site.trace u = site.trace v := by
  have prepS := site.prepare_effect u pu beforeS.ctx.live
  have prepT := site.prepare_effect v pv beforeT.ctx.live
  have sameMul := congrArg mulBase same.pc
  have fits : 0 < Crypto.Keccak256.byteLength Crypto.P256.ModMul.X86_64.instructions := by decide +kernel
  have hit := (hs.multiplierCode.code 0 fits).1
  have addr : (familyAt s.rip).address .multiply + BitVec.ofNat 64 0 = mulBase s.rip := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    change powBase s.rip + BitVec.ofNat 64 Crypto.P256.ModPow.X86_64.multiplierOffset = mulBase s.rip
    unfold powBase mulBase
    rw [BitVec.add_assoc]
    rfl
  have targetS : canonical (mulBase s.rip) = true := by rwa [addr] at hit
  have targetT : canonical (mulBase t.rip) = true := sameMul ▸ targetS
  have enterS := site.call_effect prepS targetS
  have enterT := site.call_effect prepT targetT
  have samePC := pu.trans ((congrArg (· + BitVec.ofNat 64 site.startOffset) same.pc).trans pv.symm)
  have prepTrace := plain_public samePC prepS.live prepT.live (prepare_plain site)
  have callPC := prepS.pc.trans ((congrArg (· + BitVec.ofNat 64 site.branchOffset) same.pc).trans prepT.pc.symm)
  have sameStack := beforeS.ctx.stack_public same beforeT.ctx
  have xy := beforeS.ctx.xy.trans (same.xy.trans beforeT.ctx.xy.symm)
  have point := beforeS.ctx.point.trans (same.point.trans beforeT.ctx.point.symm)
  have pointers : PublicPointers (site.callee u) (site.callee v) := by
    constructor
    · rw [enterS.stack, enterT.stack, sameStack]
    · rw [enterS.destination, enterT.destination, xy]
    · rw [enterS.lhs, enterT.lhs, xy, point]
    · rw [enterS.rhs, enterT.rhs, sameStack]
    · rw [enterS.table, enterT.table, beforeS.ctx.modulus, beforeT.ctx.modulus, same.pc]
  have traceMul := Crypto.P256.ModMul.X86_64.public_trace enterS.pc (enterT.pc.trans sameMul.symm)
    (input_values hs beforeS enterS) (input_values ht beforeT enterT) pointers
  unfold ProductSite.trace
  rw [prepTrace, callPC, sameStack, traceMul]

private theorem invocation_public {u v : Val} {a : Invocation u} {b : Invocation v} (base : u = v)
    (pointers : PublicPointers a.cpu b.cpu) (exp : initialExp a.cpu = initialExp b.cpu)
    (link : a.cpu.mem.readSize .q (returnSlot a.cpu).base = b.cpu.mem.readSize .q (returnSlot b.cpu).base) :
    a.trace = b.trace := by
  subst v
  exact Invocation.public_trace ⟨pointers, exp, link⟩

theorem power_public {s t : Cpu} {a b : Authority} (hs : WrapperEntry s a) (ht : WrapperEntry t b)
    (ps : ScopedAuthority (scope s) a) (pt : ScopedAuthority (scope t) b) (same : PublicInputs s t) :
    (hs.power_run ps).trace = (ht.power_run pt).trace := by
  have eS := power_entry_effect s hs.live hs.power_target
  have eT := power_entry_effect t ht.live ht.power_target
  have e := entry_effect s hs.live
  have e' := entry_effect t ht.live
  have prefixEq : prefixTrace s = prefixTrace t := by
    unfold prefixTrace
    rw [entry_public same hs.live ht.live, e.atCall, e'.atCall, same.pc, same.stack]
  have pointers : PublicPointers (powerEntry s) (powerEntry t) := by
    constructor
    · rw [eS.stack, eT.stack, same.stack]
    · rw [eS.destination, eT.destination, same.stack]
    · rw [eS.z, eT.z, same.point]
    · rw [eS.exponent, eT.exponent, same.pc]
    · rw [eS.modulus, eT.modulus, same.pc]
  have leftExp := (hs.power_inputs ps eS).exponent
  have rightExp := (ht.power_inputs pt eT).exponent
  have exponent := leftExp.trans rightExp.symm
  have link := (power_return_word eS).trans ((congrArg (· + 0x55#64) same.pc).trans (power_return_word eT).symm)
  have child := invocation_public (a := (hs.power_admission ps).invocation) (b := (ht.power_admission pt).invocation)
    (congrArg powBase same.pc) pointers exponent link
  change prefixTrace s ++ (hs.power_admission ps).invocation.trace = prefixTrace t ++ (ht.power_admission pt).invocation.trace
  rw [prefixEq, child]

end Discv5.Imported.Secp256k1PointAffine.X86_64
