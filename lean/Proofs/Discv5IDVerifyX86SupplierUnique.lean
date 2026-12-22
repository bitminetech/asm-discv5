import Proofs.Discv5IDVerifyX86SupplierRanges

namespace Discv5.IDVerify.Supplier.X86_64
open X86
open Crypto.Keccak256 (byteLength fetchBytes)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
set_option maxRecDepth 30000
set_option maxHeartbeats 4300000

private theorem checked_fetch {base : Val} {r : Routine} {s : Cpu} {i : Instr}
    (known : loaded ((fullFamily base).bytes r) ((fullFamily base).address r) s)
    (actual : Crypto.X86_64.FieldReplay.fetch ((fullFamily base).decoder r) ((fullFamily base).bytes r) ((fullFamily base).address r) s = some i) :
    ∃ off : Nat, (s.rip - base).toNat = routineOffset r + off ∧
      off < byteLength ((fullFamily 0#64).bytes r) ∧
      Crypto.X86_64.FieldReplay.decodeAt ((fullFamily 0#64).decoder r) ((fullFamily 0#64).bytes r) off = some i := by
  let start := (fullFamily base).address r
  let off := (s.rip - start).toNat
  have atFetch := actual
  change (do
    let expected ← Crypto.X86_64.FieldReplay.decodeAt ((fullFamily base).decoder r) ((fullFamily base).bytes r) off
    (fullFamily base).decoder r (fetchBytes (fun address => UInt8.ofBitVec (s.mem.read address)) s.rip expected.len)) =
      some i at atFetch
  obtain ⟨expected, atSite, _⟩ := Option.bind_eq_some_iff.mp atFetch
  have parsed := atSite
  rw [decoder_fixed, image_fixed] at parsed
  have extent := image_fits 0#64 r
  obtain ⟨k,within,pc⟩ := Discv5.IDSign.X86_64.linked_fetch_pc actual
  rw [image_fixed] at within
  have fits : off < byteLength ((fullFamily 0#64).bytes r) := by
    unfold off start
    rw [pc,Crypto.ARM64.Imported.address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact within
  have capacity : off < 2^64 := by omega
  have address : s.rip = start + BitVec.ofNat 64 off :=
    (Crypto.ARM64.Imported.address_reconstruct start s.rip).symm
  have decoded := fetch_loaded known address capacity atSite
  have step : expected = i := Option.some.inj (decoded.symm.trans actual)
  subst expected
  refine ⟨off, ?_, fits, parsed⟩
  rw [address, show start = base + _ from image_address base r, BitVec.add_assoc, ← BitVec.ofNat_add,
    Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem verifier_fetch_unique {base : Val} {r q : Routine} {s : Cpu} {i j : Instr}
    (images : ∀ image, loaded ((fullFamily base).bytes image) ((fullFamily base).address image) s)
    (left : Crypto.X86_64.FieldReplay.fetch ((fullFamily base).decoder r) ((fullFamily base).bytes r) ((fullFamily base).address r) s = some i)
    (right : Crypto.X86_64.FieldReplay.fetch ((fullFamily base).decoder q) ((fullFamily base).bytes q) ((fullFamily base).address q) s = some j) :
    i = j := by
  obtain ⟨off, loc, fits, decoded⟩ := checked_fetch (images r) left
  obtain ⟨other, position, within, parsed⟩ := checked_fetch (images q) right
  rcases spans_separate r q with same | before | after
  · have equal : off = other := by omega
    have image := representative_image r off
    have otherImage := representative_image q other
    rw [← image, same, equal, otherImage] at decoded
    exact Option.some.inj (decoded.symm.trans parsed)
  · unfold span at before
    dsimp only at before
    omega
  · unfold span at after
    dsimp only at after
    omega

end Discv5.IDVerify.Supplier.X86_64
