import ImportedProofs.Discv5ENRDecode.X86Copied

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64
open Discv5.Bucket.X86_64 (offset_in)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {e : Edge} {src dst : Val} {n : Nat}

theorem region_index {p start : Val} (hit : (Region.mk start n).Contains p) :
    ∃ i < n, p = start + BitVec.ofNat 64 i := by
  change start.toNat ≤ p.toNat ∧ p.toNat < start.toNat + n at hit
  let i := p.toNat - start.toNat
  refine ⟨i, by unfold i; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold i; omega : i < 2^64),
    Nat.mod_eq_of_lt (by unfold i; omega : start.toNat + i < 2^64)]
  unfold i; omega

theorem CopyMapping.separate (m : CopyMapping base layout a s) :
    (copyCode base).Disjoint (clearOutput s) := by
  intro p hit
  obtain ⟨i, hi, rfl⟩ := region_index (start := copyBase base) (n := 9) hit
  exact (m.preserved i hi).1

def compressedPtr (s : Cpu) := outputBase s + BitVec.ofNat 64 32

theorem key_region (h : ClearRights base layout a s) {p : Val}
    (hit : (Region.mk (compressedPtr s) 33).Contains p) : (clearOutput s).Contains p := by
  obtain ⟨i, inside, rfl⟩ := region_index hit
  rw [compressedPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in h.outputValid (by change 32 + i < 3208; omega)

theorem ScanState.key_slice (r : ScanState s t a off wire rows)
    (h : ClearRights base layout a s) (m : CopyMapping base layout a s) (o : OutputRights s a off wire)
    (valid : (dataBase s off).toNat + wire.size ≤ 2^64)
    {value : Record} (fit : value.offset + value.length ≤ wire.size) (len : value.length = 33) :
    CopySlice base a s (keyAddress s off value) (compressedPtr s) 33 := by
  have src := r.bytes.readable valid fit
  rw [len] at src
  refine ⟨src, ?_, ?_, fun p code hit => m.separate p code (key_region h hit),
    fun p link hit => h.apartLink p link (key_region h hit),
    fun p hit => (h.outputGranted p (key_region h hit)).1⟩
  · have bound : (outputBase s).toNat + 3208 ≤ 2^64 := h.outputValid
    change (compressedPtr s).toNat + 33 ≤ 2^64
    rw [compressedPtr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have less := Nat.mod_le ((outputBase s).toNat + 32 % 2^64) (2^64)
    omega
  · intro p inside hit
    obtain ⟨i, hi, rfl⟩ := region_index inside
    have output := key_region h hit
    rw [keyAddress, BitVec.add_assoc, ← BitVec.ofNat_add] at output
    exact o.inputApart _ (by omega) output

variable {events : List Observation}

theorem Copied.changes (c : Copied base layout a e t u src dst n events) :
    ChangesOnly (e.enter layout base t).mem u.mem dst n := by
  intro p outside
  apply c.memory
  intro hit
  obtain ⟨i, hi, eq⟩ := region_index hit
  exact outside i hi eq

theorem Copied.keeps_code (c : Copied base layout a e t u src dst n events)
    {parts : List (Array UInt8)} {addr : Val} (code : Crypto.X86_64.Linked.CodeAuthority parts addr a)
    (image : loaded parts addr t) : loaded parts addr u := by
  intro i inside
  have same : u.mem.read (addr + BitVec.ofNat 64 i) =
      (e.enter layout base t).mem.read (addr + BitVec.ofNat 64 i) := by
    apply c.memory
    intro hit
    rw [← c.area] at hit
    exact code.separate _ (code.code i inside).2 (c.entry.destinationGrant _ hit)
  exact (congrArg UInt8.ofBitVec same).trans (c.call.keeps_code code image i inside)

end Discv5.ENRDecode.X86_64
