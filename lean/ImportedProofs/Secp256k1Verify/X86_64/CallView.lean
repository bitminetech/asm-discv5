import ImportedProofs.Secp256k1Verify.X86_64.ScalarLocal
import ImportedProofs.Secp256k1Verify.X86_64.PointMulReplay
import ImportedProofs.Secp256k1Verify.X86_64.PointAddReplay
import ImportedProofs.Secp256k1Verify.X86_64.AffineReplay
import ImportedProofs.Secp256k1Verify.Point

namespace Discv5.Imported.Secp256k1Verify.X86_64
open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (Event savedReg byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint regionSlice_subset)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement read_word_of_agreement)
open Secp256k1PointAdd.X86_64 (ValueAt pointAt)
open Secp256k1PointMul.X86_64 (Reduced)
open Secp256k1PointDouble (Point FieldElement Valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def callLink (s : Cpu) := regionSlice (stack s) 912 8
def callWork (s : Cpu) := regionSlice (stack s) 0 920

structure CallView (s u : Cpu) (site : Site) : Prop where
  ready : Prepared site s.rip u (site.preparedState u)
  sp : (site.calledState u).regs.get .rsp = s.regs.get .rsp - 896#64
  pc : (site.calledState u).rip = s.rip + BitVec.ofNat 64 site.child.entryOffset
  registers : ∀ r, r ≠ .rsp → (site.calledState u).regs.get r = (site.preparedState u).regs.get r
  cells : ∀ p, ¬ (callLink s).Contains p → (site.calledState u).mem.read p = u.mem.read p

attribute [local irreducible] Site.calledState Site.preparedState

theorem Entry.call_view {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (site : Site) (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 site.argumentOffset) (state : ScalarState s u) :
    CallView s u site := by
  let root := h.executable .verify
  obtain ⟨_, ready, entry, regs, mem, _⟩ :=
    h.linked_child_entry site pc state.live state.stack (past.keeps_code root (h.code .verify))
  refine ⟨ready, ?_, entry, ?_, ?_⟩
  · rw [regs, Regs.get_set_same, state.stack, BitVec.sub_sub]
    rfl
  · intro r neq
    rw [regs, Regs.get_set_ne _ _ _ _ neq.symm]
  · intro p away
    have base : (callLink s).base = u.regs.get .rsp - 8#64 := by
      rw [state.stack]
      change s.regs.get .rsp - 1808#64 + 912#64 = s.regs.get .rsp - 888#64 - 8#64
      bv_omega
    rw [mem]
    apply store64_outside
    rw [← base]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ h.stackRead.extent (by change 912+8 ≤ 1808; decide)) p away

theorem CallView.keep {s u : Cpu} {site : Site} (view : CallView s u site)
    (r : GPR) (sp : r ≠ .rsp) (d : r ≠ .rdi) (l : r ≠ .rsi) (rt : r ≠ .rdx) (cfg : r ≠ .rcx) :
    (site.calledState u).regs.get r = u.regs.get r :=
  (view.registers r sp).trans (view.ready.saved r d l rt cfg)

theorem Entry.call_image {s u : Cpu} {a : Authority} {site : Site} (h : Entry s a)
    (view : CallView s u site) (state : ScalarState s u) (p : Val) (hit : (linked s).Contains p) :
    (site.calledState u).mem.read p = s.mem.read p := by
  have inStack := regionSlice_inside (stack s) 912 8 h.stackRead.extent (by change _ ≤ 1808; decide)
  exact (view.cells p (fun x => h.stackCode p ⟨inStack p x,hit⟩)).trans (state.stable p hit)

theorem value_at (m : Mem) (p : Val) : ValueAt m p = (readLimbs m p).value := by
  simp only [ValueAt, Crypto.P256.ModAdd.X86_64.readLimbs, readLimbs, byteView_read64]

theorem Entry.local_slice_value {s u t : Cpu} {a : Authority} (h : Entry s a) (off : Nat)
    (fit : off + 32 ≤ 888) (same : ∀ p, (pointSlot s off 32).Contains p → t.mem.read p = u.mem.read p) :
    localWord s t off = localWord s u off := by
  unfold localWord pointSlot
  have bound : 920 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1808; omega
  rw [read_limbs_of_agreement u.mem t.mem _ (regionSlice_valid _ _ _ h.stackRead.extent bound)
    (by decide : 32 ≤ 32) same]

theorem Entry.called_slice {s u : Cpu} {a : Authority} {site : Site} (h : Entry s a)
    (view : CallView s u site) (off : Nat) (fit : off + 32 ≤ 888) :
    localWord s (site.calledState u) off = localWord s u off := by
  apply h.local_slice_value off fit
  intro p hit
  exact view.cells p (fun link => regionSlices_disjoint (stack s) 912 8 (920 + off) 32
    h.stackRead.extent (by omega) (by change _ ≤ 1808; omega) p ⟨link,hit⟩)

theorem point_slot_shift (s : Cpu) (off j size : Nat) :
    (pointSlot s off size).base + BitVec.ofNat 64 j = (pointSlot s (off + j) 32).base := by
  rw [point_slot_base, point_slot_base, BitVec.ofNat_add, BitVec.add_assoc]

theorem Entry.point_unchanged {s u t : Cpu} {a : Authority} (h : Entry s a) (off : Nat)
    (fit : off + 96 ≤ 888) (same : ∀ p, (pointSlot s off 96).Contains p → t.mem.read p = u.mem.read p) :
    pointAt t.mem (pointSlot s off 96).base = pointAt u.mem (pointSlot s off 96).base ∧
      (Reduced t.mem (pointSlot s off 96).base ↔ Reduced u.mem (pointSlot s off 96).base) := by
  have keep (j : Nat) (bound : j+32 ≤ 96) :
      ValueAt t.mem ((pointSlot s off 96).base + BitVec.ofNat 64 j) =
        ValueAt u.mem ((pointSlot s off 96).base + BitVec.ofNat 64 j) := by
    rw [point_slot_shift, value_at, value_at]
    exact h.local_slice_value (off+j) (by omega) (fun p hit => same p
      (regionSlice_subset _ _ _ (920+off) 96 h.stackRead.extent (by omega) (by omega)
        (by change _ ≤ 1808; omega) p hit))
  have first := keep 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at first
  have second := keep 32 (by decide)
  have third := keep 64 (by decide)
  constructor
  · unfold pointAt
    rw [first, second, third]
  · constructor <;> intro x <;> constructor
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq first.symm) x.x
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq second.symm) x.y
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq third.symm) x.z
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq first) x.x
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq second) x.y
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq third) x.z

theorem Entry.called_point {s u : Cpu} {a : Authority} {site : Site} (h : Entry s a)
    (view : CallView s u site) (off : Nat) (fit : off + 96 ≤ 888) :
    pointAt (site.calledState u).mem (pointSlot s off 96).base = pointAt u.mem (pointSlot s off 96).base ∧
      (Reduced (site.calledState u).mem (pointSlot s off 96).base ↔ Reduced u.mem (pointSlot s off 96).base) := by
  apply h.point_unchanged off fit
  intro p hit
  exact view.cells p (fun link => regionSlices_disjoint (stack s) 912 8 (920 + off) 96
    h.stackRead.extent (by omega) (by change _ ≤ 1808; omega) p ⟨link,hit⟩)

theorem Entry.restore_scalar_state {s u t : Cpu} {a : Authority} {site : Site} (_h : Entry s a)
    (view : CallView s u site) (state : ScalarState s u) (sp : t.regs.get .rsp = u.regs.get .rsp)
    (live : t.ms = none) (saved : ∀ i : Fin 6, t.regs.get (savedReg i) = (site.calledState u).regs.get (savedReg i))
    (image : ∀ p, (linked s).Contains p → t.mem.read p = u.mem.read p) : ScalarState s t := by
  have keep (r : GPR) (i : Fin 6) (named : savedReg i = r)
      (ns : r ≠ .rsp) (d : r ≠ .rdi) (l : r ≠ .rsi) (rt : r ≠ .rdx) (cfg : r ≠ .rcx) :
      t.regs.get r = u.regs.get r := by
    have before := saved i
    rw [named] at before
    exact before.trans (view.keep r ns d l rt cfg)
  exact ⟨sp.trans state.stack, live,
    (keep .rbx 0 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.output,
    (keep .r15 5 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.orderPtr,
    fun p hit => (image p hit).trans (state.stable p hit),
    (keep .rbp 1 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.verdict⟩

end Discv5.Imported.Secp256k1Verify.X86_64
