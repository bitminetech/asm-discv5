import ImportedProofs.Secp256k1LiftX.X86_64.EntryAccess

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.Poly1305.X86_64 (DataGrants saveWord save_word_effect dataEvents data_grants_of_events)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Writable.slice)
open Crypto.ChaCha20.X86_64 (fromReg)

theorem store_events (s : Cpu) (live : s.ms = none) :
    dataEvents storeInput s = some
      ([(0 : Val), 8, 16, 24].map (fun off => ⟨true, s.regs.get .rsp + off, 8⟩)) := by
  simp only [storeInput, dataEvents, save_word_effect, live]
  simp [saveWord, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]

theorem Invocation.input_store_data {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) : DataGrants a storeInput t := by
  apply data_grants_of_events (store_events t ctx.live)
  intro access seen
  obtain ⟨offset, selected, rfl⟩ := List.mem_map.mp seen
  let slot := regionSlice (stackReserve s) 184 32
  have write := Writable.slice h.stackWrite 184 32 (by change 216 ≤ 432; decide)
  have base : slot.base = t.regs.get .rsp := by
    change (regionSlice (stackReserve s) 184 32).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide), ctx.stack]
  have allowed (off : Nat) (fits : off + 8 ≤ 32) :
      DataPermitted a ⟨true, t.regs.get .rsp + BitVec.ofNat 64 off, 8⟩ := by
    rw [← base]
    exact checked_access (r := slot) true write.extent write.write off 8 fits
  simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl
  · exact allowed 0 (by decide)
  · exact allowed 8 (by decide)
  · exact allowed 16 (by decide)
  · exact allowed 24 (by decide)

end Discv5.Imported.Secp256k1LiftX.X86_64
