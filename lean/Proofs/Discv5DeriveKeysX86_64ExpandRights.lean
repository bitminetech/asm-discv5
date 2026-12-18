import Proofs.Discv5DeriveKeysX86_64ExpandAreas

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.X86_64 (expandBuffers expand ExpandCall ExpandInvocation returnSlot expandImage)
open Crypto.HKDFSHA256.X86_64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open X86
open Crypto.X86_64 (byteView imageRegion ImageLoaded byteView_read64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

def expandRights (base : Address) (u : Cpu) (a : Authority) : Authority :=
  let b := (expansion u).scope (expandText base)
  { readable := fun p => a.readable p ∧ b.protected p
    writable := fun p => a.writable p ∧ b.exclusive p ∧ ¬ (Crypto.HKDFSHA256.X86_64.returnSlot u).Contains p
    executable := fun p => a.executable p ∧ expandText base p }

theorem expand_scoped : ScopedAuthority ((expansion u).scope (expandText base)) (expandRights base u a) :=
  ⟨fun _ h => h.2, fun _ h => h.2.1, fun _ h => .inl (.inl h.2)⟩

theorem TextGrant.canonicalAt {r : Routine} (g : TextGrant base s a r) (p : Val)
    (hit : (textRegion base r).Contains p) : canonical p = true := by
  let q := routineAddress base r
  have bound : (p - q).toNat < r.image.size := by
    change q.toNat ≤ p.toNat ∧ p.toNat < q.toNat + r.image.size at hit
    rw [BitVec.toNat_sub]; omega
  have canon := (g.rights _ bound).1
  rw [Crypto.ARM64.Imported.address_reconstruct] at canon
  exact canon

theorem ExpandImage.canonicalAt (i : ExpandImage base s a) (p : Val)
    (hit : expandText base p) : canonical p = true := by
  rcases hit with body | key | finish | sha
  · exact i.body.canonicalAt p body
  · exact i.key.canonicalAt p key
  · exact i.finish.canonicalAt p finish
  · exact i.shaCanonical p sha

theorem ExpandSite.slot (e : ExpandSite layout s u secret) (h : Layout s) :
    Window (stack s) (Crypto.HKDFSHA256.X86_64.returnSlot u) 1264 8 := by
  refine ⟨?_, h.valid, by change 1264 + 8 ≤ 2088; decide⟩
  rw [Crypto.HKDFSHA256.X86_64.returnSlot, e.stack]; exact slot_eq s

theorem ExpandSite.readArguments (e : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (base : Address) :
    ReadWord (expandRights base u a) (expansion u).length ∧
    ReadWord (expandRights base u a) (expansion u).output.base := by
  have w := e.areas h
  constructor
  · intro j hj
    have hit := caller_region_contains_offset _ w.length.valid j hj
    obtain ⟨canon, grant⟩ := g.stackRead.read _ (w.length.inside _ hit)
    exact ⟨canon, grant, .inl (.inr (.inr (.inr hit)))⟩
  · intro j hj
    have hit := caller_region_contains_offset _ w.output.valid j
      (show j < 56 by omega)
    obtain ⟨canon, grant⟩ := g.stackRead.read _ (w.output.inside _ hit)
    exact ⟨canon, grant, .inr (.inr (.inl hit))⟩

theorem ExpandImage.fetch (i : ExpandImage base s a) (u : Cpu) :
    Crypto.HKDFSHA256.X86_64.ExpandTextRights base (expandRights base u a) ∧
    (∀ j < key.image.size, (expandRights base u a).executable (routineAddress base key + BitVec.ofNat 64 j) ∧
      ¬ (expandRights base u a).writable (routineAddress base key + BitVec.ofNat 64 j)) ∧
    (∀ j < finish.image.size, (expandRights base u a).executable (routineAddress base finish + BitVec.ofNat 64 j) ∧
      ¬ (expandRights base u a).writable (routineAddress base finish + BitVec.ofNat 64 j)) ∧
    (∀ j < Crypto.X86_64.codeEnd, (expandRights base u a).executable (shaAddress base + BitVec.ofNat 64 j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨valid, exec, text⟩ := i.body.rights j hj
    exact ⟨valid, ⟨exec, .inl (caller_region_contains_offset _ i.body.valid _ hj)⟩, fun hw => text hw.1⟩
  · intro j hj
    obtain ⟨_, exec, text⟩ := i.key.rights j hj
    exact ⟨⟨exec, .inr (.inl (caller_region_contains_offset _ i.key.valid _ hj))⟩, fun hw => text hw.1⟩
  · intro j hj
    obtain ⟨_, exec, text⟩ := i.finish.rights j hj
    exact ⟨⟨exec, .inr (.inr (.inl (caller_region_contains_offset _ i.finish.valid _ hj)))⟩,
      fun hw => text hw.1⟩
  · intro j hj
    have fit : Crypto.X86_64.codeEnd ≤ (imageRegion (shaAddress base)).bytes := by
      change Crypto.X86_64.codeEnd ≤ Crypto.X86_64.image.size
      decide +kernel
    exact ⟨i.shaExecutable j hj, .inr (.inr (.inr
      (caller_region_contains_offset _ i.shaValid _ (Nat.lt_of_lt_of_le hj fit))))⟩

end Discv5.DeriveKeys.X86_64
