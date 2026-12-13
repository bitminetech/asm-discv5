import ImportedProofs.Secp256k1LiftX.X86_64.Invocation

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Discv5.Imported.Secp256k1PointAffine.X86_64
  (restrictAuthority restricted_read restricted_write restricted_code)

set_option maxRecDepth 12000 in
theorem routine_fits (r : Routine) :
    r.offset + byteLength r.bytes ≤ 0x14e8 := by
  cases r <;> decide +kernel

theorem Invocation.image_held {s : Cpu} {a : Authority} (h : Invocation s a)
    (r : Routine) (j : Nat) (inside : j < byteLength r.bytes) :
    (scope s).protected (r.address s.rip + BitVec.ofNat 64 j) := by
  have bounds := routine_fits r
  rw [Routine.address, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine .inl (.inr (.inl (caller_region_contains_offset _ h.image _ ?_)))
  change r.offset + j < 0x14e8
  omega

theorem Invocation.restrict {s : Cpu} {a : Authority} (h : Invocation s a) :
    Invocation s (restrictAuthority (scope s) a) := by
  refine { h with
    executable := fun r => restricted_code (h.executable r) (h.image_held r),
    stackRead := restricted_read h.stackRead (fun _ hit => .inr (.inl hit)),
    stackWrite := restricted_write h.stackWrite (fun _ hit => .inl hit),
    link := restricted_read h.link (fun _ hit => .inl (.inr (.inr hit))),
    input := restricted_read h.input (fun _ hit => .inl (.inl hit)),
    outputRead := restricted_read h.outputRead (fun _ hit => .inr (.inr hit)),
    outputWrite := restricted_write h.outputWrite (fun _ hit => .inr hit),
    constants := restricted_read h.constants (fun p hit => .inl (.inr (.inl
      (regionSlice_inside _ 0x1358 104 h.image (by change _ ≤ 0x14e8; decide) p hit)))),
    seven := restricted_read h.seven (fun p hit => .inl (.inr (.inl
      (regionSlice_inside _ 0x1488 32 h.image (by change _ ≤ 0x14e8; decide) p hit)))),
    exponent := restricted_read h.exponent (fun p hit => .inl (.inr (.inl
      (regionSlice_inside _ 0x14c8 32 h.image (by change _ ≤ 0x14e8; decide) p hit)))) }

theorem restrict_scoped (localScope : BorrowScope) (parent : Authority) :
    ScopedAuthority localScope (restrictAuthority localScope parent) :=
  ⟨fun _ p => p.2, fun _ p => p.2, fun _ p => p.2⟩

open Crypto.X86_64.Linked (LinkedReplay)

theorem Invocation.input_unchanged {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (path : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s trace t)
    {p : Val} (hit : (inputRegion s).Contains p) : t.mem.read p = s.mem.read p := by
  apply path.keeps_unwritable
  rintro ⟨_, scratch | output⟩
  · exact h.stackInput p ⟨scratch, hit⟩
  · exact h.outputInput p ⟨output, hit⟩

theorem Invocation.image_unchanged {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (path : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s trace t)
    {p : Val} (hit : (linkedImage s).Contains p) : t.mem.read p = s.mem.read p := by
  apply path.keeps_unwritable
  rintro ⟨_, scratch | output⟩
  · exact h.stackCode p ⟨scratch, hit⟩
  · exact h.outputCode p ⟨output, hit⟩

end Discv5.Imported.Secp256k1LiftX.X86_64
