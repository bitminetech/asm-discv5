import ImportedProofs.Secp256k1LiftX.X86_64.WrapperView
import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperEntry

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (savedBase returnSlots popInstruction releaseFrame release_step)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Kzg.FrMul.X86_64 (restore_grants)
open Crypto.ChaCha20.X86_64 (returnInstr)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice)

private theorem pop_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

theorem Invocation.leave_data {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) : DataGrants a leaveCode t := by
  change DataGrants a (⟨.bin .add .q (.reg .rsp) (.imm 200), 7⟩ ::
    (returnSlots.map popInstruction ++ [returnInstr])) t
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ ctx.live]
  let saved := regionSlice (stackReserve s) 384 48
  have saveRead := Readable.slice h.stackRead 384 48 (by change 432 ≤ 432; decide)
  have base : saved.base = savedBase s := by
    change (regionSlice (stackReserve s) 384 48).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have safe : ∀ r ∈ returnSlots, r.1 ≠ GPR.rsp := by decide +kernel
  apply pop_data
  refine restore_grants returnSlots saved.base 0 (releaseFrame t 200 7) ctx.live ?_ safe (by decide) ?_
  · change (t.regs.set .rsp (t.regs.get .rsp + 200#64)).get .rsp = saved.base + BitVec.ofNat 64 0
    rw [Regs.get_set_same, ctx.stack, base, savedBase]
    bv_omega
  · intro j _ aligned extent
    change j + 8 ≤ 56 at extent
    by_cases savedOffset : j + 8 ≤ 48
    · exact checked_access (r := saved) false saveRead.extent saveRead.read _ _ savedOffset
    · have onlyLink : j = 48 := by omega
      have address : saved.base + BitVec.ofNat 64 j = (returnSlot s).base := by
        rw [onlyLink, base, savedBase, BitVec.sub_add_cancel]
        rfl
      rw [address]
      have rights := checked_access false h.link.extent h.link.read 0 8 (by change 8 ≤ 8; decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using rights

end Discv5.Imported.Secp256k1LiftX.X86_64
