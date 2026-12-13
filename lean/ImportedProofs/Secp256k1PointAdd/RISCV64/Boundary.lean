import ImportedProofs.Secp256k1PointAdd.RISCV64.Public

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Images Replay fetch_head)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Secp256k1PointAffine.RISCV64 (limbs_region)

theorem image_contains {base : Addr} (inv : Invocation base) (image : Image)
    (off : Nat) (fit : off < byteLength ((familyAt base).bytes image)) :
    (codeRegion base image).Contains ((familyAt base).address image + BitVec.ofNat 64 off) := by
  have shape : codeRegion base image = Crypto.HMACSHA256.regionSlice (fetchRegion base image) 0
      (byteLength ((familyAt base).bytes image)) := by
    change Region.mk (imageAddress base image) _ = Region.mk (imageAddress base image + 0#64) _
    rw [BitVec.add_zero]
    rfl
  have valid : (codeRegion base image).Valid := by
    rw [shape]
    exact regionSlice_valid _ _ _ (inv.codeValid image) (by
      change 0 + byteLength (imageBytes image) ≤ byteLength (imageBytes image) + 2
      omega)
  exact caller_region_contains_offset _ valid off fit

theorem code_protected {base : Addr} (inv : Invocation base) (image : Image)
    (off : Nat) (fit : off < byteLength ((familyAt base).bytes image)) :
    (scopeAt base inv.cpu).protected ((familyAt base).address image + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨image, code_inside (image_contains inv image off fit)⟩)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
theorem trace_before_return {base : Addr} (inv : Invocation base)
    {s out : CPU} {events : List (List Access)} (path : Replay (familyAt base) s events out) :
    ∀ group ∈ events, ∀ bytes, group.head? ≠ some (.fetch (inv.cpu.reg 1) bytes) := by
  induction path with
  | nil => simp
  | @step s next r op tail fetched permit rest ih =>
    intro group seen bytes fetchedLink
    rcases List.mem_cons.mp seen with rfl | downstream
    · have pcEq : s.pc = inv.cpu.reg 1 := by
        rw [fetch_head op s, List.head?_cons] at fetchedLink
        exact (Access.fetch.inj (Option.some.inj fetchedLink)).1
      unfold Images.fetch at fetched
      obtain ⟨localOp, d, _⟩ := Option.bind_eq_some_iff.mp fetched
      obtain ⟨site⟩ := (familyAt base).decoded_bytes d
      have member : site.bytes ∈ (familyAt base).bytes r :=
        (congrArg (site.bytes ∈ ·) site.partition).mpr
          (List.mem_append_right _ List.mem_cons_self)
      have checked : (imageBytes r).all (fun b => decide (0 < b.size)) = true := by
        cases r with
        | wrapper => decide +kernel
        | child n => cases n <;> decide +kernel
      have pos : 0 < localOp.width := site.size ▸ of_decide_eq_true (List.all_eq_true.mp checked _ member)
      have span := (familyAt base).decode_extent d
      have within := image_contains inv r (s.pc - (familyAt base).address r).toNat (by omega)
      rw [address_reconstruct] at within
      exact inv.returnOutside r (pcEq ▸ within)
    · exact ih group downstream bytes fetchedLink

structure Result {base : Addr} (inv : Invocation base) (scope : BorrowScope) (s : CPU) : Prop where
  output : Output inv s
  pc : s.pc = inv.cpu.reg 1
  sp : s.reg 2 = inv.cpu.reg 2
  saved : ∀ slot ∈ frameSlots, s.reg slot.register = inv.cpu.reg slot.register
  gp : s.reg 3 = inv.cpu.reg 3
  tp : s.reg 4 = inv.cpu.reg 4
  frame : ∀ p, scope.protected p → ¬ (stack inv.cpu).Contains p → ¬ (destination inv.cpu).Contains p →
    s.mem.cells p = inv.cpu.mem.cells p

theorem transfer_output {base : Addr} {inv : Invocation base} {s t : CPU} {P : Addr → Prop}
    (out : Output inv s) (agrees : BorrowAgreement P s t)
    (protect : ∀ p, (destination inv.cpu).Contains p → P p) : Output inv t := by
  have coord (off : Nat) (fits : off + 32 ≤ 96) :
      ValueAt t.mem ((destination inv.cpu).base + BitVec.ofNat 64 off) =
        ValueAt s.mem ((destination inv.cpu).base + BitVec.ofNat 64 off) := by
    let part := Crypto.HMACSHA256.regionSlice (destination inv.cpu) off 32
    have eq := limbs_region (r := part) rfl (regionSlice_valid _ _ _ inv.outputWrite.extent fits)
      (fun p hit => (agrees.memory p (protect p
        (Crypto.HMACSHA256.regionSlice_inside _ _ _ inv.outputWrite.extent fits p hit))).symm)
    exact congrArg Words.value eq
  have x := coord 0 (by decide)
  simp only [BitVec.add_zero] at x
  have y := coord 32 (by decide)
  have z := coord 64 (by decide)
  refine ⟨?_, x.symm ▸ out.x, y.symm ▸ out.y, z.symm ▸ out.z⟩
  unfold pointAt
  rw [x, y, z]
  exact out.value

attribute [local irreducible] finishedAt ValueAt

theorem finish_agrees {base : Addr} {inv : Invocation base} {s : CPU} {scope : BorrowScope}
    (effect : SerialEffect inv) (h : BorrowAgreement scope.protected (finishedAt inv.cpu) s)
    (protect : ∀ p, (destination inv.cpu).Contains p → scope.protected p) : Result inv scope s := by
  have regs (r : Crypto.RISCV64.Reg) : s.reg r = (finishedAt inv.cpu).reg r := by
    unfold CPU.reg
    rw [← h.registers]
  exact ⟨transfer_output effect.output h protect, h.pc.symm.trans effect.pc,
    (regs 2).trans effect.sp, fun slot hit => (regs _).trans (effect.savedRegs slot hit),
    (regs 3).trans (effect.platform 3 (.inl rfl)), (regs 4).trans (effect.platform 4 (.inr rfl)),
    fun p held outside noName => (h.memory p held).symm.trans (effect.frame p outside noName)⟩

end Discv5.Imported.Secp256k1PointAdd.RISCV64
