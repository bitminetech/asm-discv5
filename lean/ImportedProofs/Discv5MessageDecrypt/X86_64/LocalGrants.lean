import ImportedProofs.Discv5MessageDecrypt.X86_64.Layout

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.AES128GCMAE.X86_64 (ReadRegion WriteRegion)
open Crypto.AES128CTR.X86_64 (CtrLocalForm ctrAccesses)

theorem contains_at {r : Region} (valid : r.Valid) (off : Nat) (inside : off < r.bytes) :
    r.Contains (r.base + BitVec.ofNat 64 off) := by
  change r.base.toNat + r.bytes ≤ 2^64 at valid
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + off < 2 ^ 64)]
  omega

theorem offset_of_contains {r : Region} {p : Val} (hit : r.Contains p) :
    ∃ k < r.bytes, p = r.base + BitVec.ofNat 64 k := by
  let k := p.toNat - r.base.toNat
  have pb := p.isLt
  change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes at hit
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [k]; omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by dsimp [k]; omega : r.base.toNat + k < 2 ^ 64)]
  dsimp [k]
  omega

theorem instruction_grant {a : Authority} {base : Val} {copy gcm : UInt32}
    (grants : CodeAuthority (chunks copy gcm) base a) {s : Cpu} {site : Nat} {i : Instr}
    (pc : s.rip = base + BitVec.ofNat 64 site) (fits : site + i.len ≤ extent) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  intro p h
  obtain ⟨n, hn, rfl⟩ := h
  change n < i.len at hn
  rw [show (⟨false, s.rip, i.len⟩ : DataAccess).address = s.rip from rfl, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grants.code _ (by rw [chunks_length]; omega)

abbrev DataGrants (authority : Authority) (accesses : List DataAccess) :=
  ∀ a ∈ accesses, ∀ p, DataByte a p → canonical p = true ∧
    if a.write then authority.writable p else authority.readable p

theorem empty_data (a : Authority) : DataGrants a [] := fun _ h => False.elim (List.not_mem_nil h)

theorem read_data {a : Authority} {r : Region} (access : ReadRegion a r) (off width : Nat)
    (fits : off + width ≤ r.bytes) :
    DataGrants a [⟨false, r.base + BitVec.ofNat 64 off, width⟩] := by
  intro o present p touched
  obtain rfl := List.mem_singleton.mp present
  obtain ⟨j, hj, rfl⟩ := touched
  change j < width at hj
  change canonical (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧ _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact access.read _ (contains_at access.valid _ (by omega))

theorem write_data {a : Authority} {r : Region} (access : WriteRegion a r) (off width : Nat)
    (fits : off + width ≤ r.bytes) :
    DataGrants a [⟨true, r.base + BitVec.ofNat 64 off, width⟩] := by
  intro o present p touched
  obtain rfl := List.mem_singleton.mp present
  obtain ⟨j, hj, rfl⟩ := touched
  change j < width at hj
  change canonical (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧ _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact access.write _ (contains_at access.valid _ (by omega))

theorem wrapper_step {base : Val} {copy gcm : UInt32} {a : Authority} {s : Cpu}
    {site : Nat} {i : Instr} {data : List DataAccess}
    (code : CodeAuthority (chunks copy gcm) base a)
    (image : (site, i) ∈ linkedSites copy gcm)
    (pc : s.rip = base + BitVec.ofNat 64 site) (live : s.ms = none)
    (fits : site + i.len ≤ extent) (form : CtrLocalForm i)
    (observed : ctrAccesses s i = some data) (grants : DataGrants a data) :
    WrapperStep base copy gcm a s site i data :=
  ⟨image, pc, live, form, observed, ⟨instruction_grant code pc fits, grants⟩⟩

end Discv5.MessageDecrypt.X86_64
