import Proofs.Discv5DeriveKeysX86_64Resources

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (extract extractCallee extractFrame ExtractCall extractReturnSlot extractCodeRegion ExtractTextRights)
open X86
open Crypto.X86_64 (byteView imageRegion ImageLoaded byteView_read64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

def textRegion (base : Address) (r : Routine) : Region :=
  ⟨routineAddress base r, r.image.size⟩

structure TextGrant (base : Address) (s : Cpu) (a : Authority) (r : Routine) : Prop where
  valid : (textRegion base r).Valid
  away : (stack s).Disjoint (textRegion base r)
  loaded : r.Loaded (routineAddress base r) s.mem.read
  rights : ∀ j < r.image.size,
    let p := routineAddress base r + BitVec.ofNat 64 j
    canonical p = true ∧ a.executable p ∧ ¬ a.writable p

theorem TextGrant.transfer {r : Routine} (c : TextGrant base s a r)
    (kept : ∀ q, ¬ (stack s).Contains q → (byteView v.mem).cells q = (byteView s.mem).cells q) :
    r.Loaded (routineAddress base r) v.mem.read := by
  intro j hj
  have hit := caller_region_contains_offset _ c.valid j hj
  have eq := kept (routineAddress base r + BitVec.ofNat 64 j) fun h => c.away _ ⟨h, hit⟩
  exact (read8_of_cell _ eq).trans (c.loaded j hj)

theorem TextGrant.exec {r : Routine} (c : TextGrant base s a r)
    (choice : r = Crypto.HMACSHA256.X86_64.entry ∨ r = key ∨ r = finish) (u : Cpu) :
    ∀ j < r.image.size, canonical (routineAddress base r + BitVec.ofNat 64 j) = true ∧
      (hashRights base u a).executable (routineAddress base r + BitVec.ofNat 64 j) := by
  intro j hj
  obtain ⟨valid, exec, _⟩ := c.rights j hj
  exact ⟨valid, exec, .inl (.inl (.inr ⟨r, choice, caller_region_contains_offset _ c.valid j hj⟩))⟩

structure HashImage (base : Address) (s : Cpu) (a : Authority) : Prop extends HashLayout base s a where
  entry : TextGrant base s a Crypto.HMACSHA256.X86_64.entry
  key : TextGrant base s a key
  finish : TextGrant base s a finish
  sha : ImageLoaded (shaAddress base) s.mem
  extract : TextGrant base s a extract

theorem HashImage.shaAt (i : HashImage base s a)
    (kept : ∀ q, ¬ (stack s).Contains q → (byteView v.mem).cells q = (byteView s.mem).cells q) :
    ImageLoaded (shaAddress base) v.mem := by
  intro j hj
  have eq := kept (shaAddress base + BitVec.ofNat 64 j) fun h =>
    i.stackSha _ ⟨h, caller_region_contains_offset _ i.shaValid j hj⟩
  exact (read8_of_cell _ eq).trans (i.sha j hj)

theorem ExtractSite.fetch (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : HashImage base s a) :
    EntryFetchAuthority base (extractCallee base u) 136 (hashRights base u a) := by
  have e := site.hmac h base
  have b := e.scratchWindow h
  have t := e.retWindow h
  have f := site.frameWindow h
  refine ⟨i.entry.exec (.inl rfl) u, fun j hj hw => (i.entry.rights j hj).2.2 hw.1,
    i.key.exec (.inr (.inl rfl)) u, fun j hj hw => (i.key.rights j hj).2.2 hw.1,
    i.finish.exec (.inr (.inr rfl)) u, fun j hj hw => (i.finish.rights j hj).2.2 hw.1,
    i.finish.transfer e.outside,
    fun p hit => ⟨(g.stackWrite.write _ (b.inside p hit)).2, .inr (.inr (.inl hit))⟩, ?_⟩
  intro j hj
  have hit := caller_region_contains_offset _ t.valid j hj
  obtain ⟨canon, grant⟩ := g.stackRead.read _ (t.inside _ hit)
  refine ⟨canon, grant, .inr (.inl ?_)⟩
  rw [e.stack, extractFrame, site.stack, BitVec.sub_sub]
  exact caller_region_contains_offset _ (show Region.Valid ⟨frameSP s - 24#64, 16⟩ by
    simpa only [extractFrame, site.stack, BitVec.sub_sub, show 8#64 + 16#64 = 24#64 by rfl]
      using f.valid) j (show j < 16 by omega)

end Discv5.DeriveKeys.X86_64
