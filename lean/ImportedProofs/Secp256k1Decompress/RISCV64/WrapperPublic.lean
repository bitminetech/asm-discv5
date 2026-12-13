import ImportedProofs.Secp256k1Decompress.RISCV64.Serial
import ImportedProofs.Secp256k1LiftX.RISCV64.NativePublic

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute projectAll public_fragment observations observations_append)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint regionSlice)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Secp256k1LiftX (ProjectivePoint liftX)
open Secp256k1LiftX.RISCV64 (fragment_trace serial_public first_return_prefix imageAt)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (wrapper_public)

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2 = t.reg 2
  source : s.reg 10 = t.reg 10
  destination : s.reg 11 = t.reg 11
  link : s.reg 1 = t.reg 1
  tag : inputTag s = inputTag t
  coordinate : inputX s = inputX t

theorem SamePublic.in_view {s t : CPU} (same : SamePublic s t) :
    SamePublic (borrowedView s) (borrowedView t) :=
  ⟨same.pc, same.sp, same.source, same.destination, same.link, same.tag, same.coordinate⟩

private theorem terminal_trace {code : List Op} {last : Op} {known : List Reg} {s t : CPU} {width : Nat}
    (same : PublicFlow known s t)
    (cert : ((projectAll code).bind fun ops => publicPath ops known).isSome = true)
    (terminal : ∀ u, last.accesses u = [Access.fetch u.pc width]) :
    observations (code ++ [last]) s = observations (code ++ [last]) t := by
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp cert
  have both := public_fragment same checked
  rw [observations_append, observations_append, both.1]
  change _ ++ [last.accesses (execute code s)] = _ ++ [last.accesses (execute code t)]
  rw [terminal, terminal, both.2.pc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem SamePublic.lift_prefix {s t : CPU} (same : SamePublic s t) : liftEvents s = liftEvents t := by
  have entry : PublicFlow [2] s t := ⟨same.pc, fun r h => by
    have eq : r = 2 := by simpa using h
    rw [eq, same.sp]⟩
  have a := enter_effect s
  have b := enter_effect t
  have next : PublicFlow [0, 2, 10, 11] (entered s) (entered t) := by
    refine ⟨by rw [show (entered s).pc = _ from a.pc, show (entered t).pc = _ from b.pc, same.pc], ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [reg_zero, reg_zero]
    · exact a.stack.trans ((congrArg (· - 272#64) same.sp).trans b.stack.symm)
    · exact (a.registers _ (by decide)).trans (same.source.trans (b.registers _ (by decide)).symm)
    · exact (a.registers _ (by decide)).trans (same.destination.trans (b.registers _ (by decide)).symm)
  unfold liftEvents
  rw [fragment_trace entry (by decide +kernel),
    terminal_trace next (by decide +kernel) (fun _ => rfl : ∀ u, liftCall.accesses u = [Access.fetch u.pc 4])]

set_option maxRecDepth 18000 in
theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations leaveFrame s = observations leaveFrame t := by
  have same : PublicFlow [2] s t := ⟨pc, fun r hit => by
    have eq : r = 2 := by simpa using hit
    rw [eq, sp]⟩
  have shape : leaveFrame = leaveFrame.take 14 ++ [scalar .ret 2] := by decide +kernel
  rw [shape]
  exact terminal_trace same (by decide +kernel) (fun _ => rfl)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem publish_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (output : s.reg 18 = t.reg 18) : observations publish s = observations publish t := by
  have same : PublicFlow [0, 2, 18] s t := by
    refine ⟨pc, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · rw [reg_zero, reg_zero]
    · exact sp
    · exact output
  exact fragment_trace same (by decide +kernel)

theorem affine_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (affineArguments ++ [affineCall]) s = observations (affineArguments ++ [affineCall]) t := by
  have same : PublicFlow [0, 2] s t := by
    refine ⟨pc, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · rw [reg_zero, reg_zero]
    · exact sp
  exact terminal_trace same (by decide +kernel) (fun _ => rfl)

private theorem SamePublic.lift {s t : CPU} (same : SamePublic s t) (h : Entry s) (k : Entry t) :
    Secp256k1LiftX.RISCV64.SamePublic (liftState s) (liftState t) := by
  have a := lift_entry s
  have b := lift_entry t
  refine ⟨?_, ?_, ?_, ?_, ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [a.pc, b.pc, same.pc]
  · rw [a.stack, b.stack, same.sp]
  · rw [a.output, b.output, same.sp]
  · rw [a.input, b.input, same.source]
  · rw [a.lr, b.lr, same.pc]
  · rw [h.lift_input.1, k.lift_input.1, same.tag]
  · apply Crypto.P256.PointLoad.words_value_injective
    rw [h.lift_input.2, k.lift_input.2, same.coordinate]

private theorem Entry.lift_continuation {s : CPU} (h : Entry s) :
    ¬ (imageAt (liftState s)).Contains ((liftState s).reg 1) := by
  rw [child_image, (lift_entry s).lr]
  have earlier : (regionSlice (linked s) 0 0x1960).Contains (s.pc + 0x28#64) := by
    have point := caller_region_contains_offset (regionSlice (linked s) 0 0x1960)
      (Crypto.HMACSHA256.regionSlice_valid _ _ _ h.imageRead.extent (by change _ ≤ 0x2b58; decide)) 0x28 (by change 0x28 < 0x1960; decide)
    simpa only [regionSlice, linked, BitVec.add_zero] using point
  intro overlap
  exact regionSlices_disjoint (linked s) 0 0x1960 0x1960 0x11f8 h.imageRead.extent
    (by decide) (by change _ ≤ 0x2b58; decide) _ ⟨earlier, overlap⟩

theorem SamePublic.lift_trace {s t a b : CPU} {left right : List (List Access)} (same : SamePublic s t)
    (h : CallableEntry s) (k : CallableEntry t) (p : LiftReturned s a) (q : LiftReturned t b)
    (first : LiftTrace s a left) (second : LiftTrace t b right) : left = right := by
  obtain ⟨x, rfl, hl⟩ := first
  obtain ⟨y, rfl, hr⟩ := second
  have cs := lift_ready h.geometry h.lift_fetch
  have ct := lift_ready k.geometry k.lift_fetch
  obtain ⟨trace, u, v, pathU, pathV, resultU, resultV, _⟩ :=
    serial_public (same.lift h.geometry k.geometry) cs ct
      (h.geometry.lift_constants h.constants) (k.geometry.lift_constants k.constants)
  have pathA : Replay (Secp256k1LiftX.RISCV64.images (liftState s).pc) (liftState s) x a := by
    rw [(lift_entry s).pc]; exact hl
  have pathB : Replay (Secp256k1LiftX.RISCV64.images (liftState t).pc) (liftState t) y b := by
    rw [(lift_entry t).pc]; exact hr
  have first := (first_return_prefix cs h.geometry.lift_continuation pathU resultU.pc pathA).2
    (p.pc.trans (lift_entry s).lr.symm)
  have second := (first_return_prefix ct k.geometry.lift_continuation pathV resultV.pc pathB).2
    (q.pc.trans (lift_entry t).lr.symm)
  rw [first.1, second.1, same.lift_prefix]

end Discv5.Imported.Secp256k1Decompress.RISCV64
