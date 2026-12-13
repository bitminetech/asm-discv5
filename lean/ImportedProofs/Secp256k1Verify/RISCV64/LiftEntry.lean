import ImportedProofs.Secp256k1Verify.RISCV64.Admission
import ImportedProofs.Secp256k1LiftX.RISCV64.WrapperView

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint disjoint_subsets frame_base_end)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Readable.replay Writable.slice Writable.replay)
open Secp256k1LiftX.RISCV64 (stackAt outputAt inputAt imageAt fetchRegion child_fetch_within
  child_fetch_fits EntryResources)

set_option maxRecDepth 16000

theorem child_stack (s : CPU) : stackAt (liftState s) = regionSlice (stack s) 480 512 := by
  unfold stackAt
  rw [(lift_entry s).stack, stack, stackRegion_slice _ _ _ _ (by decide)]
  simp only [stackRegion, BitVec.sub_sub]
  rfl

theorem child_output (s : CPU) : outputAt (liftState s) = regionSlice (stack s) 992 96 := by
  unfold outputAt
  rw [(lift_entry s).output, stack, stackRegion_slice _ _ _ _ (by decide)]

theorem child_input (s : CPU) : inputAt (liftState s) = source s := by
  unfold inputAt source
  rw [(lift_entry s).input]

theorem child_image (s : CPU) : imageAt (liftState s) = regionSlice (linked s) 0x750 0x11f8 := by
  unfold imageAt linked regionSlice
  rw [(lift_entry s).pc]

def saveArea (s : CPU) := regionSlice (stack s) 1824 104

theorem save_base (s : CPU) : (saveArea s).base = savedBase s := by
  unfold saveArea stack savedBase
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem Entry.lift_outside_save {s : CPU} (h : Entry s) (p : Addr)
    (away : ¬ (saveArea s).Contains p) : (liftState s).mem.cells p = s.mem.cells p := by
  have read := Readable.slice h.stackRead 1824 104 (by decide) (by decide : 1824 + 104 ≤ 1936)
  have separation := caller_outside_delta (saveArea s) read.extent p away
  rw [save_base] at separation
  rw [(lift_entry s).memory]
  exact (enter_effect s).outside p separation

theorem Entry.lift_outside {s : CPU} (h : Entry s) (p : Addr)
    (away : ¬ (stack s).Contains p) : (liftState s).mem.cells p = s.mem.cells p :=
  h.lift_outside_save p (fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change 1824 + 104 ≤ 1936; decide) p hit))

theorem Entry.lift_image_cells {s : CPU} (h : Entry s) (p : Addr) (hit : (linked s).Contains p) :
    (liftState s).mem.cells p = s.mem.cells p :=
  h.lift_outside p (fun scratch => h.stackImage p ⟨scratch, hit⟩)

attribute [local irreducible] liftState in
set_option maxHeartbeats 12000000 in
theorem Entry.admit_lift {s : CPU} (h : Entry s)
    (fetch : ∀ r, (liftState s).mem.canExec (fetchRegion (liftState s).pc r).base
      (fetchRegion (liftState s).pc r).bytes = true) : EntryResources (liftState s) := by
  let t := liftState s
  have path := h.lift_run
  have st := Readable.replay h.stackRead path
  have wr := Writable.replay h.stackWrite path
  have im := Readable.replay h.imageRead path
  have stackInside := regionSlice_inside (stack s) 480 512 h.stackRead.extent (by change 480 + 512 ≤ 1936; decide)
  have outputInside := regionSlice_inside (stack s) 992 96 h.stackRead.extent (by change 992 + 96 ≤ 1936; decide)
  have imageInside := regionSlice_inside (linked s) 0x750 0x11f8 h.imageRead.extent (by change 0x750 + 0x11f8 ≤ 0x1988; decide)
  have linkedCode := loaded_lift (path.keeps_code h.loaded)
  have code : CodeGrants ((images s.pc).bytes (.lift .lift)) ((images s.pc).address (.lift .lift)) t :=
    path.keeps_exec (h.executable (.lift .lift))
  have ready : Secp256k1LiftX.RISCV64.Grants t.pc t := by
    rw [(lift_entry s).pc]
    exact ⟨linkedCode, by
      simpa only [images, liftImages, Secp256k1LiftX.RISCV64.images,
        Secp256k1LiftX.RISCV64.Routine.offset, Secp256k1LiftX.RISCV64.Routine.bytes,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using code⟩
  have top : ((liftState s).reg 2).toNat + 944 = (s.reg 2).toNat :=
    (lift_entry s).stack ▸ frame_base_end _ _ (by have := h.room; omega)
  refine ⟨ready, by have := h.room; omega, by have := h.aligned; omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fetch, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(lift_entry s).lr, BitVec.toNat_add]
    have align := h.imageRead.aligned
    change s.pc.toNat % 8 = 0 at align
    change (s.pc.toNat + 0x50) % 2 ^ 64 % 2 = 0
    omega
  · rw [child_stack]
    exact Readable.slice st _ _ (by decide) (by change _ ≤ 1936; decide)
  · rw [child_stack]
    exact Writable.slice wr _ _ (by decide) (by change _ ≤ 1936; decide)
  · rw [child_input]
    exact h.inputValid
  · rw [child_input]
    intro p hit
    have grant : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted, Width.bytes, Nat.mod_one] using h.inputRead p hit
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using path.keeps_access _ grant
  · rw [child_output]
    exact Readable.slice st _ _ (by decide) (by change _ ≤ 1936; decide)
  · rw [child_output]
    exact Writable.slice wr _ _ (by decide) (by change _ ≤ 1936; decide)
  · rw [child_image]
    exact Readable.slice im _ _ (by decide) (by change _ ≤ 0x1988; decide)
  · rw [child_stack, child_input]
    exact disjoint_subsets h.stackInput stackInside (fun _ hit => hit)
  · rw [child_stack, child_output]
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 1936; decide)
  · rw [child_stack, child_image]
    exact disjoint_subsets h.stackImage stackInside imageInside
  · rw [child_output, child_input]
    exact disjoint_subsets h.stackInput outputInside (fun _ hit => hit)
  · rw [child_output, child_image]
    exact disjoint_subsets h.stackImage outputInside imageInside

end Discv5.Imported.Secp256k1Verify.RISCV64
