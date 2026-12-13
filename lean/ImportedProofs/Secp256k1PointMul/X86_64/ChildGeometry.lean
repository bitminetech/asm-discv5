import ImportedProofs.Secp256k1PointMul.X86_64.Control

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)
open Crypto.X86_64 (DataByte read64_write64)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)

def restrict (s : BorrowScope) (a : Authority) : Authority where
  readable p := a.readable p ∧ s.protected p
  writable p := a.writable p ∧ s.exclusive p
  executable p := a.executable p ∧ s.protected p

theorem restrict_scoped (s : BorrowScope) (a : Authority) : ScopedAuthority s (restrict s a) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

theorem restrict_read {scope : BorrowScope} {a : Authority} {r : Region}
    (canRead : Readable a r) (held : ∀ p, r.Contains p → scope.protected p) :
    Readable (restrict scope a) r := by
  intro p hit
  exact ⟨(canRead p hit).1, (canRead p hit).2, held p hit⟩

theorem restrict_write {scope : BorrowScope} {a : Authority} {r : Region}
    (canWrite : Writable a r) (held : ∀ p, r.Contains p → scope.exclusive p) :
    Writable (restrict scope a) r := by
  intro p hit
  exact ⟨(canWrite p hit).1, (canWrite p hit).2, held p hit⟩

theorem restrict_code {scope : BorrowScope} {a : Authority} {bytes : List (Array UInt8)} {base : Val}
    (canFetch : CodeAuthority bytes base a)
    (held : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j)) :
    CodeAuthority bytes base (restrict scope a) :=
  ⟨fun j hit => ⟨(canFetch.code j hit).1, (canFetch.code j hit).2, held j hit⟩,
    fun p execute write => canFetch.separate p execute.1 write.1⟩

theorem widen {Image : Type} {family : Family Image} {scope : BorrowScope} {a : Authority}
    {s t : Cpu} {events} (run : LinkedReplay family (restrict scope a) s events t) :
    LinkedReplay family a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetch form observed rights _ ih =>
    refine .step live fetch form observed ⟨?_, ?_⟩ ih
    · intro p hit
      exact ⟨(rights.1 p hit).1, (rights.1 p hit).2.1⟩
    · intro access member p hit
      obtain ⟨canonical, permitted⟩ := rights.2 access member p hit
      refine ⟨canonical, ?_⟩
      cases h : access.write <;> simp only [h, Bool.false_eq_true, if_false, if_true, restrict] at permitted ⊢ <;>
        exact permitted.1

theorem childLink_valid {s : Cpu} (h : (stack s).Valid) : (childLink s).Valid :=
  regionSlice_valid _ _ _ h (by decide : 560 + 8 ≤ 912)

theorem childLink_inside {s : Cpu} (h : (stack s).Valid) (p : Val) :
    (childLink s).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ h (by decide : 560 + 8 ≤ 912) p

theorem nested_valid {s : Cpu} (h : (stack s).Valid) {bytes : Nat} (fits : bytes ≤ 560) :
    (nested s bytes).Valid :=
  regionSlice_valid _ _ _ h (by omega : 560 - bytes + bytes ≤ 912)

theorem nested_inside {s : Cpu} (h : (stack s).Valid) {bytes : Nat} (fits : bytes ≤ 560) (p : Val) :
    (nested s bytes).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ h (by omega : 560 - bytes + bytes ≤ 912) p

theorem nested_disjoint_link {s : Cpu} (h : (stack s).Valid) {bytes : Nat} (fits : bytes ≤ 560) :
    (nested s bytes).Disjoint (childLink s) := by
  exact regionSlices_disjoint _ _ _ _ _ h (by omega) (by decide : 560 + 8 ≤ 912)

theorem nested_disjoint_local {s : Cpu} (h : (stack s).Valid) {bytes : Nat} (fits : bytes ≤ 560)
    (slot : Local) : (nested s bytes).Disjoint (localRegion s slot) := by
  cases slot <;> apply regionSlices_disjoint _ _ _ _ _ h <;> simp [Local.offset, stack, privateBytes] <;> omega

private theorem swap_disjoint {a b : Region} (h : a.Disjoint b) : b.Disjoint a :=
  fun p both => h p both.symm

private theorem local_fits (slot : Local) : slot.offset + 96 ≤ 912 := by
  cases slot <;> decide

theorem local_disjoint_link {s : Cpu} (h : (stack s).Valid) (slot : Local) :
    (localRegion s slot).Disjoint (childLink s) :=
  swap_disjoint (regionSlices_disjoint _ _ _ _ _ h (by cases slot <;> decide) (local_fits slot))

private theorem local_disjoint_order {s : Cpu} (h : (stack s).Valid) (a b : Local)
    (ordered : a.offset + 96 ≤ b.offset) :
    (localRegion s a).Disjoint (localRegion s b) :=
  regionSlices_disjoint _ _ _ _ _ h ordered (local_fits b)

theorem local_disjoint {s : Cpu} (h : (stack s).Valid) {a b : Local} (neq : a ≠ b) :
    (localRegion s a).Disjoint (localRegion s b) := by
  cases a <;> cases b <;> first
    | contradiction
    | exact local_disjoint_order h _ _ (by decide)
    | exact swap_disjoint (local_disjoint_order h _ _ (by decide))

theorem local_aligned {s : Cpu} (h : (s.regs.get .rsp).toNat % 16 = 8) (slot : Local) :
    (localRegion s slot).base.toNat % 8 = 0 := by
  have even : (s.regs.get .rsp).toNat % 8 = 0 := by omega
  rw [local_base]
  cases slot <;> unfold coreSP Local.offset <;> bv_omega

theorem child_stack_aligned {s : Cpu} (h : (s.regs.get .rsp).toNat % 16 = 8) :
    (childLink s).base.toNat % 16 = 8 := by
  rw [child_link_base]
  unfold coreSP
  bv_omega

theorem push_slot {base : Val} (inv : Invocation base) {s : Cpu} (active : s.regs.get .rsp = coreSP inv.cpu) :
    ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ inv.authority.writable p := by
  rintro _ ⟨j, inside, rfl⟩
  rw [active, ← child_link_base]
  exact inv.stackWrite _ (childLink_inside inv.stackValid _
    (caller_region_contains_offset _ (childLink_valid inv.stackValid) j inside))

structure CallEffect (target continuation : Val) (s t : Cpu) : Prop where
  pc : t.rip = target
  rsp : t.regs.get .rsp = s.regs.get .rsp - 8#64
  returned : t.mem.readSize .q (t.regs.get .rsp) = continuation
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) continuation
  retained : ∀ r, r ≠ .rsp → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem call_effect {s : Cpu} {disp target continuation : Val}
    (live : s.ms = none) (following : s.rip + 5#64 = continuation)
    (linked : continuation + disp = target) (canonicalTarget : canonical target = true) :
    CallEffect target continuation s (step ⟨.call (.rel disp), 5⟩ s) := by
  rw [step_call_rel disp live (by rw [following, linked]; exact canonicalTarget), following, linked]
  refine ⟨rfl, ?_, ?_, rfl, ?_, live⟩
  · change (s.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp = _
    rw [Regs.get_set_same]
  · rw [Regs.get_set_same]
    exact read64_write64 _ _ _
  · intro r neq
    exact Regs.get_set_ne _ _ _ _ neq.symm

theorem double_effect {base : Val} {s : Cpu} (live : s.ms = none)
    (site : s.rip = base + 0x124) (target : canonical (doubleBase base) = true) :
    CallEffect (doubleBase base) (base + 0x129) s (step doubleJump s) := by
  exact call_effect live (by rw [site, BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) target

theorem add_effect {base : Val} {s : Cpu} (live : s.ms = none)
    (site : s.rip = base + 0x139) (target : canonical (addBase base) = true) :
    CallEffect (addBase base) (base + 0x13e) s (step addJump s) := by
  exact call_effect live (by rw [site, BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) target

end Discv5.Imported.Secp256k1PointMul.X86_64
