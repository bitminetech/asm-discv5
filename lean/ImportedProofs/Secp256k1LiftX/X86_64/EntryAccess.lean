import ImportedProofs.Secp256k1LiftX.X86_64.WrapperCalls
import Proofs.P256PointLoad.X86CoordinatePath

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (saveSlots savedBase)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append callerEnter dataEvents data_grants_of_events)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted pushInstruction push_grants)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice Writable.slice)
open Crypto.P256.PointLoad.X86_64 (coordinate_observations inputReads modulusReads)
open Crypto.ChaCha20.X86_64 (execute)

private theorem push_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map pushInstruction) s) :
    DataGrants a (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot rest ih => exact ⟨grants.1, ih _ grants.2⟩

theorem Invocation.enter_data {s : Cpu} {a : Authority} (h : Invocation s a) :
    DataGrants a enterCode s := by
  let saved := regionSlice (stackReserve s) 384 48
  have grant := Writable.slice h.stackWrite 384 48 (by change 432 ≤ 432; decide)
  have address : saved.base = savedBase s := by
    change (regionSlice (stackReserve s) 384 48).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have slots (off : Nat) (fit : off + 8 ≤ 48) :
      DataPermitted a ⟨true, savedBase s + BitVec.ofNat 64 off, 8⟩ := by
    rw [← address]
    exact checked_access (r := saved) true grant.extent grant.write off 8 fit
  have reserves : DataGrants a (saveSlots.map pushInstruction) s :=
    push_data _ _ (push_grants saveSlots (savedBase s) s h.live (BitVec.sub_add_cancel _ _).symm slots)
  unfold enterCode callerEnter
  rw [data_grants_append, data_grants_append]
  exact ⟨⟨reserves, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem Invocation.tag_data {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) : DataGrants a tagCode t := by
  have allowed : DataPermitted a ⟨false, t.regs.get .rbp, 1⟩ := by
    rw [ctx.input]
    simpa only [inputRegion, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      checked_access false h.input.extent h.input.read 0 1 (by change 1 ≤ 33; decide)
  refine ⟨⟨_, rfl, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  intro event member
  rw [List.mem_singleton.mp member]
  change DataPermitted a ⟨false, ({ base := some .rbp } : Ea).addr t (t.rip + 5#64), 1⟩
  simpa [Ea.addr, Ea.offset] using allowed

theorem Invocation.coordinate_data {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) : DataGrants a coordinateCode t := by
  apply data_grants_of_events (coordinate_observations t 1 0x1bc#64 ctx.live)
  intro access here
  rw [List.mem_append, ctx.input, ctx.table] at here
  rcases here with fromInput | fromTable
  · unfold inputReads at fromInput
    obtain ⟨offset, selected, rfl⟩ := List.mem_map.mp fromInput
    have fit : offset + 8 ≤ 33 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
      rcases selected with rfl | rfl | rfl | rfl <;> decide
    exact checked_access false h.input.extent h.input.read offset 8 fit
  · unfold modulusReads at fromTable
    obtain ⟨offset, selected, rfl⟩ := List.mem_map.mp fromTable
    have allowed (off : Nat) (fit : off + 8 ≤ 104) :
        DataPermitted a ⟨false, (constantsRegion s).base + BitVec.ofNat 64 off, 8⟩ :=
      checked_access false h.constants.extent h.constants.read off 8 fit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl | rfl | rfl
    · exact allowed 0 (by decide)
    · exact allowed 8 (by decide)
    · exact allowed 16 (by decide)
    · exact allowed 24 (by decide)

end Discv5.Imported.Secp256k1LiftX.X86_64
