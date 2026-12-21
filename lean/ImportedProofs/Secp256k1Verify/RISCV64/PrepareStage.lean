import ImportedProofs.Secp256k1Verify.RISCV64.PrepareMemory
import ImportedProofs.Secp256k1Verify.RISCV64.PointLocals
import ImportedProofs.Secp256k1Verify.RISCV64.ScalarFrames
import ImportedProofs.Secp256k1Verify.Point
import Proofs.X25519Invert.RISCV64PublicBoundary

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint regionSlice_subset)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X25519.Invert.RISCV64 (observations copyPrefix)
open Crypto.P256.ModPow.RISCV64 (run read_limbs_of_agreement)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Secp256k1PointMul.RISCV64 (pointAt ValueAt)
open Secp256k1PointDouble (montgomeryPoint prime)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

structure PreparedScalars (s u t : CPU) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 Site.encodeS.argumentOffset
  state : ScalarState s t
  inputs : ScalarInputs s t (rValue s) (sValue s) (hashValue s)
  generator : LocalPoint s t 96
  generatorValue : pointAt t.mem (pointSlot s 96 96).base = generatorProjective
  frame : ∀ p, ¬ (pointSlot s 96 96).Contains p → ¬ (pointSlot s 768 64).Contains p →
    t.mem.cells p = u.mem.cells p

private theorem copied_count : initializeScalarOne.length + copyRadixSquare.length +
    (globalAddress 0x31a).length + (copyPrefix 6 2 0 0x60 4 2 8).length +
    ((globalAddress 0x212).length + (copyPrefix 6 2 0x28 0xa0 4 2 4).length) ≤ 42 := by decide +kernel

private theorem Entry.local_slice_value {s u t : CPU} (h : Entry s) (off : Nat)
    (fit : off + 32 ≤ 944) (same : ∀ p, (pointSlot s off 32).Contains p → t.mem.cells p = u.mem.cells p) :
    localWord s t off = localWord s u off := by
  have bound : 992 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1936; omega
  exact congrArg Crypto.P256.ModAdd.Words.value
    (read_limbs_of_agreement u.mem t.mem _ (regionSlice_valid _ _ _ h.stackRead.extent bound)
      (by change 32 ≤ 32; decide) same)

private theorem point_slot_shift (s : CPU) (off j n : Nat) :
    (pointSlot s off n).base + BitVec.ofNat 64 j = (pointSlot s (off + j) 32).base := by
  rw [point_slot_base, point_slot_base, BitVec.ofNat_add, BitVec.add_assoc]

private theorem radix_control (u : CPU) : (run copyRadixSquare u).pc = u.pc + 32#64 := by
  rw [radix_copy_definition]
  exact copy_pc u 25 2 0x48 0x320 4 4 4 (by decide)

private theorem coordinates_control (u : CPU) : (run copyGeneratorCoordinates u).pc = u.pc + 56#64 := by
  rw [coordinates_copy_definition, show run (globalAddress 0x31a ++ copyPrefix 6 2 0 0x60 4 2 8) u =
    run (copyPrefix 6 2 0 0x60 4 2 8) (run (globalAddress 0x31a) u) from List.foldl_append]
  change (Crypto.X25519.Invert.RISCV64.execute (copyPrefix 6 2 0 0x60 4 2 8)
    (Crypto.X25519.Invert.RISCV64.execute (globalAddress 0x31a) u)).pc = _
  rw [copy_pc _ 6 2 0 0x60 4 2 8 (by decide), (global_address_effect u 0x31a).pc, BitVec.add_assoc]
  rfl

private theorem height_control (u : CPU) : (run copyGeneratorHeight u).pc = u.pc + 32#64 := by
  rw [height_copy_definition, show run (globalAddress 0x212 ++ copyPrefix 6 2 0x28 0xa0 4 2 4) u =
    run (copyPrefix 6 2 0x28 0xa0 4 2 4) (run (globalAddress 0x212) u) from List.foldl_append]
  change (Crypto.X25519.Invert.RISCV64.execute (copyPrefix 6 2 0x28 0xa0 4 2 4)
    (Crypto.X25519.Invert.RISCV64.execute (globalAddress 0x212) u)).pc = _
  rw [copy_pc _ 6 2 0x28 0xa0 4 2 4 (by decide), (global_address_effect u 0x212).pc, BitVec.add_assoc]
  rfl

attribute [local irreducible] initializeScalarOne copyRadixSquare copyGeneratorCoordinates copyGeneratorHeight

theorem Entry.prepare_stage_observed {s u earlier : CPU} {history : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s history u) (hash : HashPrepared s earlier u) :
    ∃ t, Replay (images s.pc) u (observations prepareData u) t ∧
      PreparedScalars s u t ∧ (observations prepareData u).length ≤ 42 := by
  let v := run initializeScalarOne u
  let w := run copyRadixSquare v
  let x := run copyGeneratorCoordinates w
  let t := run copyGeneratorHeight x
  have init := h.initialize_replay past hash.pc hash.state.stack
  have ve := initialize_memory u
  have vPC : v.pc = s.pc + 0x54e#64 := by rw [ve.1,hash.pc,BitVec.add_assoc]; rfl
  have vSP := (ve.2.1 2 (by decide)).trans hash.state.stack
  have vOrder := (ve.2.1 25 (by decide)).trans hash.state.orderPtr
  let throughV := past.append init
  obtain ⟨radix,we⟩ := h.radix_replay throughV vPC vSP vOrder
  have wPC : w.pc = s.pc + 0x56e#64 := by rw [radix_control,vPC,BitVec.add_assoc]; rfl
  have wReg (r : Reg) (kept : r ≠ 5#5) : w.reg r = u.reg r := (we.regs r kept).trans (ve.2.1 r kept)
  have wSP := (wReg 2 (by decide)).trans hash.state.stack
  let throughW := throughV.append radix
  obtain ⟨coords,xe⟩ := h.coordinates_replay throughW wPC wSP
  have xShift : GlobalAddress w (run (globalAddress 0x31a) w) 0x31a :=
    global_address_effect w 0x31a
  have xPC : x.pc = s.pc + 0x5a6#64 := by rw [coordinates_control,wPC,BitVec.add_assoc]; rfl
  have xReg (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) : x.reg r = u.reg r :=
    (xe.regs r a).trans ((xShift.saved r b).trans (wReg r a))
  have xSP := (xReg 2 (by decide) (by decide)).trans hash.state.stack
  let throughX := throughW.append coords
  obtain ⟨height,te⟩ := h.height_replay throughX xPC xSP
  have tShift : GlobalAddress x (run (globalAddress 0x212) x) 0x212 :=
    global_address_effect x 0x212
  have tReg (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) : t.reg r = u.reg r :=
    (te.regs r a).trans ((tShift.saved r b).trans (xReg r a b))
  have vMem : v.mem = writeLimbs u.mem (pointSlot s 768 32).base ⟨1#64,0#64,0#64,0#64⟩ := by
    rw [ve.2.2, point_slot_base, hash.state.stack]
  have source (m : Memory) (off start target : Nat) (add : off + start = target) :
      (fun i => m.read64 ((s.pc + BitVec.ofNat 64 off) + BitVec.ofNat 64 (start + 8 * i))) =
      (fun i => m.read64 (s.pc + BitVec.ofNat 64 (target + 8 * i))) := by
    funext i
    rw [← add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  have wMem : w.mem = writeWords v.mem (pointSlot s 800 (8 * 4)).base
      (fun i => v.mem.read64 (s.pc + BitVec.ofNat 64 (0x1868 + 8 * i))) 4 := by
    rw [we.memory,vOrder,vSP,point_slot_base,source v.mem 0x1820 0x48 0x1868 (by decide)]
  have xSrc : (run (globalAddress 0x31a) w).reg 6 = s.pc + BitVec.ofNat 64 0x1888 := by
    rw [xShift.address,wPC,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have xMem : x.mem = writeWords w.mem (pointSlot s 96 (8 * 8)).base
      (fun i => w.mem.read64 (s.pc + BitVec.ofNat 64 (0x1888 + 8 * i))) 8 := by
    rw [xe.memory,xSrc,xShift.saved 2 (by decide),wSP,xShift.memory,point_slot_base,
      source w.mem 0x1888 0 0x1888 (by decide)]
  have tSrc : (run (globalAddress 0x212) x).reg 6 = s.pc + BitVec.ofNat 64 0x17b8 := by
    rw [tShift.address,xPC,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have tMem : t.mem = writeWords x.mem (pointSlot s 160 (8 * 4)).base
      (fun i => x.mem.read64 (s.pc + BitVec.ofNat 64 (0x17e0 + 8 * i))) 4 := by
    rw [te.memory,tSrc,tShift.saved 2 (by decide),xSP,tShift.memory,point_slot_base,
      source x.mem 0x17b8 0x28 0x17e0 (by decide)]
  have vFrame (p : Addr) (away : ¬ (pointSlot s 768 32).Contains p) : v.mem.cells p = u.mem.cells p := by
    rw [vMem]
    exact h.scalar_store_frame _ 768 _ p (by decide) away
  have wFrame (p : Addr) (away : ¬ (pointSlot s 800 32).Contains p) : w.mem.cells p = v.mem.cells p := by
    rw [wMem]
    exact h.copy_frame _ 800 4 _ (by decide) p away
  have xFrame (p : Addr) (away : ¬ (pointSlot s 96 64).Contains p) : x.mem.cells p = w.mem.cells p := by
    rw [xMem]
    exact h.copy_frame _ 96 8 _ (by decide) p away
  have tFrame (p : Addr) (away : ¬ (pointSlot s 160 32).Contains p) : t.mem.cells p = x.mem.cells p := by
    rw [tMem]
    exact h.copy_frame _ 160 4 _ (by decide) p away
  have imageAvoid (off len : Nat) (fit : off + len ≤ 944) (p : Addr) (hit : (linked s).Contains p) :
      ¬ (pointSlot s off len).Contains p := fun wrote =>
    h.stackImage p ⟨regionSlice_inside (stack s) (992 + off) len h.stackRead.extent
      (by change _ ≤ 1936; omega) p wrote,hit⟩
  have vImage (p : Addr) (hit : (linked s).Contains p) : v.mem.cells p = s.mem.cells p :=
    (vFrame p (imageAvoid 768 32 (by decide) p hit)).trans (hash.state.stable p hit)
  have wImage (p : Addr) (hit : (linked s).Contains p) : w.mem.cells p = s.mem.cells p :=
    (wFrame p (imageAvoid 800 32 (by decide) p hit)).trans (vImage p hit)
  have xImage (p : Addr) (hit : (linked s).Contains p) : x.mem.cells p = s.mem.cells p :=
    (xFrame p (imageAvoid 96 64 (by decide) p hit)).trans (wImage p hit)
  have tImage (p : Addr) (hit : (linked s).Contains p) : t.mem.cells p = s.mem.cells p :=
    (tFrame p (imageAvoid 160 32 (by decide) p hit)).trans (xImage p hit)
  have frame (p : Addr) (gen : ¬ (pointSlot s 96 96).Contains p)
      (scalars : ¬ (pointSlot s 768 64).Contains p) : t.mem.cells p = u.mem.cells p := by
    have avoid (off len lo total : Nat) (lower : lo ≤ off) (fit : off + len ≤ lo + total)
        (bound : lo + total ≤ 944) (outside : ¬ (pointSlot s lo total).Contains p) :
        ¬ (pointSlot s off len).Contains p := fun hit => outside
      (regionSlice_subset _ (992 + off) len (992 + lo) total h.stackRead.extent (by omega) (by omega)
        (by change _ ≤ 1936; omega) p hit)
    exact (tFrame p (avoid 160 32 96 96 (by decide) (by decide) (by decide) gen)).trans
      ((xFrame p (avoid 96 64 96 96 (by decide) (by decide) (by decide) gen)).trans
        ((wFrame p (avoid 800 32 768 64 (by decide) (by decide) (by decide) scalars)).trans
          (vFrame p (avoid 768 32 768 64 (by decide) (by decide) (by decide) scalars))))
  have same (off : Nat) (lo : 544 ≤ off) (hi : off + 32 ≤ 640) : localWord s t off = localWord s u off :=
    h.local_slice_value off (by omega) (fun p hit => frame p
      (fun wrote => regionSlices_disjoint _ 1088 96 (992 + off) 32 h.stackRead.extent
        (by omega) (by change _ ≤ 1936; omega) p ⟨wrote,hit⟩)
      (fun wrote => regionSlices_disjoint _ (992 + off) 32 1760 64 h.stackRead.extent
        (by omega) (by change _ ≤ 1936; decide) p ⟨hit,wrote⟩))
  have keep (off update len : Nat) (fit : off + 32 ≤ 944) (bound : update+len ≤ 944)
      (disjoint : off + 32 ≤ update ∨ update+len ≤ off) (before after : CPU)
      (effect : ∀ p, ¬ (pointSlot s update len).Contains p → after.mem.cells p = before.mem.cells p) :
      localWord s after off = localWord s before off := by
    apply h.local_slice_value off fit
    intro p hit
    apply effect
    intro wrote
    rcases disjoint with early | late
    · exact regionSlices_disjoint _ (992 + off) 32 (992+update) len h.stackRead.extent
        (by omega) (by change _ ≤ 1936; omega) p ⟨hit,wrote⟩
    · exact regionSlices_disjoint _ (992+update) len (992 + off) 32 h.stackRead.extent
        (by omega) (by change _ ≤ 1936; omega) p ⟨wrote,hit⟩
  have one : localWord s t 768 = 1 := by
    rw [keep 768 160 32 (by decide) (by decide) (by decide) x t tFrame,
      keep 768 96 64 (by decide) (by decide) (by decide) w x xFrame,
      keep 768 800 32 (by decide) (by decide) (by decide) v w wFrame]
    unfold localWord
    rw [vMem, read_written_scalar]
    decide
  have rr : localWord s t 800 = montgomeryR2 := by
    rw [keep 800 160 32 (by decide) (by decide) (by decide) x t tFrame,
      keep 800 96 64 (by decide) (by decide) (by decide) w x xFrame]
    exact (h.copied_local_word v.mem 800 0x1868 4 0 (by decide) (by decide) vImage wMem).trans curve.orderR2
  have gx : localWord s t 96 = 0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097 := by
    rw [keep 96 160 32 (by decide) (by decide) (by decide) x t tFrame]
    exact (h.copied_local_word w.mem 96 0x1888 8 0 (by decide) (by decide) wImage xMem).trans curve.gx
  have gy : localWord s t 128 = 0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2 := by
    rw [keep 128 160 32 (by decide) (by decide) (by decide) x t tFrame]
    exact (h.copied_local_word w.mem 96 0x1888 8 4 (by decide) (by decide) wImage xMem).trans curve.gy
  have gz : localWord s t 160 = 0x1000003d1 :=
    (h.copied_local_word x.mem 160 0x17e0 4 0 (by decide) (by decide) xImage tMem).trans
      (curve.fieldOne.trans Secp256k1LiftX.montgomery_one)
  have xs : ValueAt t.mem (pointSlot s 96 96).base = localWord s t 96 := rfl
  have ys : ValueAt t.mem ((pointSlot s 96 96).base + 32#64) = localWord s t 128 := by
    rw [point_slot_shift]
    rfl
  have zs : ValueAt t.mem ((pointSlot s 96 96).base + 64#64) = localWord s t 160 := by
    rw [point_slot_shift]
    rfl
  have gen : pointAt t.mem (pointSlot s 96 96).base = generatorProjective := by
    change Secp256k1PointDouble.montgomeryPoint (ValueAt t.mem (pointSlot s 96 96).base)
      (ValueAt t.mem ((pointSlot s 96 96).base + 32#64))
      (ValueAt t.mem ((pointSlot s 96 96).base + 64#64)) = generatorProjective
    rw [xs, ys, zs, gx, gy, gz]
    exact generator_bytes
  have reduced : Secp256k1PointMul.RISCV64.Reduced t.mem (pointSlot s 96 96).base := by
    constructor
    · change ValueAt t.mem (pointSlot s 96 96).base < prime
      rw [xs, gx]; decide +kernel
    · change ValueAt t.mem ((pointSlot s 96 96).base + 32#64) < prime
      rw [ys, gy]; decide +kernel
    · change ValueAt t.mem ((pointSlot s 96 96).base + 64#64) < prime
      rw [zs, gz]; decide +kernel
  have trace : observations prepareData u =
      (((observations initializeScalarOne u ++ observations copyRadixSquare v) ++
        (observations (globalAddress 0x31a) w ++
          observations (copyPrefix 6 2 0 0x60 4 2 8) (run (globalAddress 0x31a) w))) ++
        (observations (globalAddress 0x212) x ++
          observations (copyPrefix 6 2 0x28 0xa0 4 2 4) (run (globalAddress 0x212) x))) := by
    unfold prepareData
    simp only [Crypto.X25519.Invert.RISCV64.observations_append]
    have left : Crypto.X25519.Invert.RISCV64.execute (initializeScalarOne ++ copyRadixSquare) u = w :=
      List.foldl_append
    have next : Crypto.X25519.Invert.RISCV64.execute
        (initializeScalarOne ++ copyRadixSquare ++ copyGeneratorCoordinates) u = x := by
      rw [show Crypto.X25519.Invert.RISCV64.execute
        (initializeScalarOne ++ copyRadixSquare ++ copyGeneratorCoordinates) u =
          run copyGeneratorCoordinates
            (Crypto.X25519.Invert.RISCV64.execute (initializeScalarOne ++ copyRadixSquare) u)
        from List.foldl_append, left]
    rw [left,next,coordinates_copy_definition,height_copy_definition]
    simp only [Crypto.X25519.Invert.RISCV64.observations_append]
    rfl
  refine ⟨t,?_,
    ⟨?_, ⟨(tReg 2 (by decide) (by decide)).trans hash.state.stack,
      (tReg 20 (by decide) (by decide)).trans hash.state.output,
      (tReg 25 (by decide) (by decide)).trans hash.state.orderPtr,tImage⟩,
    ⟨(same 544 (by decide) (by decide)).trans hash.first,(same 576 (by decide) (by decide)).trans hash.second,
      (same 608 (by decide) (by decide)).trans hash.hash,one,rr⟩,⟨reduced,gen.symm ▸ generator_valid⟩,gen,frame⟩,?_⟩
  · rw [trace]
    exact ((init.append radix).append coords).append height
  · rw [height_control,xPC,BitVec.add_assoc]
    rfl
  · simp only [observations_length]
    decide +kernel

theorem Entry.prepare_stage {s u earlier : CPU} {history : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s history u) (hash : HashPrepared s earlier u) :
    ∃ t events, Replay (images s.pc) u events t ∧ PreparedScalars s u t ∧ events.length ≤ 42 := by
  obtain ⟨t, replay, prepared, bound⟩ := h.prepare_stage_observed curve past hash
  exact ⟨t, observations prepareData u, replay, prepared, bound⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
