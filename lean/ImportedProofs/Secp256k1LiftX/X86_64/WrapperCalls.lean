import ImportedProofs.Secp256k1LiftX.X86_64.WrapperView
import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperEntry

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Writable.slice)

theorem CallSite.prepare_grants (site : CallSite) (a : Authority) (s : Cpu) :
    DataGrants a site.prepare s := by
  cases site <;>
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem Invocation.call_slot {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) :
    ∀ p, DataByte ⟨true, t.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p := by
  let slot := regionSlice (stackReserve s) 176 8
  have grant := Writable.slice h.stackWrite 176 8 (by change 184 ≤ 432; decide)
  have right := checked_access (r := slot) true grant.extent grant.write 0 8 (by change 8 ≤ 8; decide)
  have address : slot.base = t.regs.get .rsp - 8#64 := by
    change (regionSlice (stackReserve s) 176 8).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide), ctx.stack, BitVec.sub_sub]
    rfl
  simpa only [address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using right

theorem Invocation.linked_call_exact {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (site : CallSite) (ctx : BodyContext s t)
    (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (past : LinkedReplay (family s.rip) a s trace t) :
    Called site s.rip t (site.enter t) ∧
      LinkedReplay (family s.rip) a t (site.enterTrace t) (site.enter t) := by
  have target : canonical (s.rip + BitVec.ofNat 64 site.targetOffset) = true :=
    h.near site.targetOffset (by change site.targetOffset < 0x14e8; cases site <;> decide)
  have code := h.executable .lift
  have loaded := past.keeps_code code (h.code .lift)
  have address : Routine.address s.rip .lift = s.rip := BitVec.add_zero _
  rw [address] at code loaded
  have rights : CodeAuthority instructions s.rip a := ⟨code.code, code.separate⟩
  exact ⟨site.enter_effect pc ctx.live target,
    site.enter_replay_exact pc ctx.live loaded rights (site.prepare_grants a t) (h.call_slot ctx)⟩

theorem Invocation.linked_call {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (site : CallSite) (ctx : BodyContext s t)
    (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (past : LinkedReplay (family s.rip) a s trace t) :
    Called site s.rip t (site.enter t) ∧
      ∃ events, LinkedReplay (family s.rip) a t events (site.enter t) :=
  let checked := h.linked_call_exact site ctx pc past
  ⟨checked.1, _, checked.2⟩

end Discv5.Imported.Secp256k1LiftX.X86_64
