import Proofs.Discv5IDVerifyX86SupplierLayout

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.Linked (Family)
open Crypto.Keccak256 (byteLength)

def image (base : Val) : Region := ⟨base,0x1998⟩

variable {base : Val}

structure Inside (base start : Val) (size : Nat) : Prop where
  valid : (Region.mk start size).Valid
  within : ∀ p, (Region.mk start size).Contains p → (image base).Contains p

theorem inside {off : Val} {n : Nat} (valid : (image base).Valid)
    (bound : off.toNat + n ≤ 6088) : Inside base (base + off) n := by
  have fit : off.toNat + n ≤ (image base).bytes := by
    change _ ≤ 6552
    omega
  have eq : regionSlice (image base) off.toNat n = ⟨base + off,n⟩ := by
    simp [regionSlice,image]
  have extent := regionSlice_valid _ _ _ valid fit
  have hit := regionSlice_inside _ _ _ valid fit
  rw [eq] at extent hit
  exact ⟨extent,hit⟩

theorem Fits.inside_image {ι : Type} {f g : Family ι} {j : ι}
    (h : Fits base f g j) (valid : (image base).Valid) :
    Inside base (f.address j) (byteLength (f.bytes j)) := by
  rw [h.1,h.2.1]
  exact inside valid h.2.2

theorem Inside.held {start : Val} {n : Nat} (h : Inside base start n)
    {outer : BorrowScope} (protectedText : ∀ p, (image base).Contains p → outer.protected p)
    (i : Nat) (bound : i < n) : outer.protected (start + BitVec.ofNat 64 i) :=
  protectedText _ (h.within _ (caller_region_contains_offset _ h.valid _ bound))

theorem protect {outer : BorrowScope} (valid : (image base).Valid)
    (protectedText : ∀ p, (image base).Contains p → outer.protected p) :
    ProtectedCode base outer :=
  ⟨fun j => ((parent_fits base j).inside_image valid).held protectedText,
    fun j => ((mul_fits base j).inside_image valid).held protectedText,
    fun j => ((lift_fits base j).inside_image valid).held protectedText,
    fun j => ((inverse_fits base j).inside_image valid).held protectedText,
    fun j => (inside valid (scalar_fits j)).held protectedText⟩

theorem text_inside (valid : (image base).Valid) {p} (hit : linkedText base p) :
    (image base).Contains p := by
  rcases hit with ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩
  · exact ((lift_fits base j).inside_image valid).within p h
  · exact ((parent_fits base j).inside_image valid).within p h
  · exact ((mul_fits base j).inside_image valid).within p h
  · exact ((inverse_fits base j).inside_image valid).within p h
  · exact (inside valid (scalar_fits j)).within p h

theorem fetch_inside {a : Authority} {outer : BorrowScope} {s t : Cpu}
    {env : Environment outer} {tick : Nat} {events : List Event}
    (valid : (image base).Valid) (ran : Interleaved base a env tick s events t) :
    ∀ e ∈ events, (image base).Contains e.1 := by
  let text : BorrowScope := ⟨(image base).Contains,fun _ => False⟩
  have covered : ProtectedCode base text := protect valid (fun _ h => .inl h)
  exact fun e hit => (fetch covered ran e hit).elim id False.elim

end Discv5.IDVerify.Supplier.X86_64
