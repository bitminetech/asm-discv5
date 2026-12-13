import ImportedProofs.Secp256k1Verify.X86_64.PrepareMemory
import ImportedProofs.Secp256k1Verify.X86_64.HashStage
import ImportedProofs.Secp256k1Verify.X86_64.PointChain
import ImportedProofs.Secp256k1Verify.X86_64.ScalarMemory

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint regionSlice_subset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointAdd.X86_64 (pointAt ValueAt)
open Secp256k1PointDouble (montgomeryPoint prime)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

structure PreparedScalars (s u t : Cpu) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 Site.encodeS.argumentOffset
  state : ScalarState s t
  inputs : ScalarInputs s t (rValue s) (sValue s) (hashValue s)
  generator : LocalPoint s t 96
  generatorValue : pointAt t.mem (pointSlot s 96 96).base = generatorProjective
  frame : ∀ p, ¬ (pointSlot s 96 96).Contains p → ¬ (pointSlot s 768 64).Contains p →
    t.mem.read p = u.mem.read p

private theorem preparation_step_bound : initializeScalarOne.length + copyRadixSquare.length +
    copyGeneratorCoordinates.length + copyGeneratorHeight.length ≤ 40 := by decide +kernel

attribute [local irreducible] initializeScalarOne copyRadixSquare copyGeneratorCoordinates copyGeneratorHeight

def PrepareTrace (s u : Cpu) (events : List Event) : Prop :=
  ∃ v w x, LocalTraceAt s u 0x186 ∧ LocalTraceAt s v 0x1b6 ∧ LocalTraceAt s w 0x1e6 ∧
    LocalTraceAt s x 0x240 ∧ v.regs.get .r15 = s.rip + 0x1830#64 ∧
    events = ((parentTrace initializeScalarOne u ++ parentTrace copyRadixSquare v) ++
      parentTrace copyGeneratorCoordinates w) ++ parentTrace copyGeneratorHeight x

theorem Entry.prepare_stage_observed {s u earlier : Cpu} {a : Authority} {history : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (fullFamily s.rip) a s history u)
    (hash : HashPrepared s earlier u) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ PreparedScalars s u t ∧ events.length ≤ 40 ∧ PrepareTrace s u events := by
  let v := execute initializeScalarOne u
  let w := execute copyRadixSquare v
  let x := execute copyGeneratorCoordinates w
  let t := execute copyGeneratorHeight x
  let root := h.executable .verify
  obtain ⟨init, ve⟩ := h.initialize_replay hash.pc hash.state.live hash.state.stack
    (past.keeps_code root (h.code .verify))
  have vPC : v.rip = s.rip + 0x1b6#64 := by rw [ve.pc, hash.pc, BitVec.add_assoc]; rfl
  have vReg (r : GPR) : v.regs.get r = u.regs.get r := congrArg (·.get r) ve.registers
  have vSP := (vReg .rsp).trans hash.state.stack
  have vLive := ve.live.trans hash.state.live
  have vOrder := (vReg .r15).trans hash.state.orderPtr
  let throughV := past.append (widen_replay init)
  obtain ⟨radix, we⟩ := h.radix_replay vPC vLive vSP vOrder (throughV.keeps_code root (h.code .verify))
  have wPC : w.rip = s.rip + 0x1e6#64 := by rw [(radix_copy_control v vLive).pc, vPC, BitVec.add_assoc]; rfl
  have wReg (r : GPR) (kept : r ≠ .rax) : w.regs.get r = u.regs.get r := (we.regs r kept).trans (vReg r)
  have wSP := (wReg .rsp (by decide)).trans hash.state.stack
  let throughW := throughV.append (widen_replay radix)
  obtain ⟨coords, xe⟩ := h.coordinates_replay wPC we.live wSP (throughW.keeps_code root (h.code .verify))
  have xControl := generator_copy_control w we.live
  have xPC : x.rip = s.rip + 0x240#64 := by rw [xControl.1, wPC, BitVec.add_assoc]; rfl
  have xReg (r : GPR) (a b) : x.regs.get r = u.regs.get r := (xControl.2.2 r a b).trans (wReg r a)
  have xSP := (xReg .rsp (by decide) (by decide)).trans hash.state.stack
  let throughX := throughW.append (widen_replay coords)
  obtain ⟨height, te⟩ := h.height_replay xPC xe.live xSP (throughX.keeps_code root (h.code .verify))
  have tControl := height_copy_control x xe.live
  have tReg (r : GPR) (a b) : t.regs.get r = u.regs.get r := (tControl.2.2 r a b).trans (xReg r a b)
  have vMem : v.mem = Crypto.P256.ModMul.X86_64.writeLimbs u.mem (pointSlot s 768 32).base ⟨1#64,0#64,0#64,0#64⟩ := by
    rw [ve.memory, point_slot_base, hash.state.stack]
  have source (m : Mem) (off start target : Nat) (add : off + start = target) :
      (fun i => m.readSize .q ((s.rip + BitVec.ofNat 64 off) + BitVec.ofNat 64 (start+8*i))) =
      (fun i => m.readSize .q (s.rip + BitVec.ofNat 64 (target+8*i))) := by
    funext i
    rw [← add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  have wMem : w.mem = Crypto.X25519.Mul.X86_64.writes v.mem (pointSlot s 800 (8*4)).base
      (fun i => v.mem.readSize .q (s.rip + BitVec.ofNat 64 (0x1878 + 8*i))) 4 := by
    rw [we.memory, vOrder, vSP, point_slot_base, source v.mem 0x1830 0x48 0x1878 (by decide)]
  have xShift := global_address_effect w 0x16ab we.live
  have xSrc : (step (globalAddress 0x16ab) w).regs.get .rdx = s.rip + BitVec.ofNat 64 0x1898 := by
    rw [xShift, Regs.get_set_same, wPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have xMem : x.mem = Crypto.X25519.Mul.X86_64.writes w.mem (pointSlot s 96 (8*8)).base
      (fun i => w.mem.readSize .q (s.rip + BitVec.ofNat 64 (0x1898 + 8*i))) 8 := by
    rw [xe.memory, xSrc]
    have ptr : (step (globalAddress 0x16ab) w).regs.get .rsp = s.regs.get .rsp - 888#64 := by
      rw [xShift, Regs.get_set_ne _ _ _ _ (by decide), wSP]
    rw [ptr, point_slot_base, show (step (globalAddress 0x16ab) w).mem = w.mem by rw [xShift],
      source w.mem 0x1898 0 0x1898 (by decide)]
  have tShift := global_address_effect x 0x1581 xe.live
  have tSrc : (step (globalAddress 0x1581) x).regs.get .rdx = s.rip + BitVec.ofNat 64 0x17c8 := by
    rw [tShift, Regs.get_set_same, xPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have tMem : t.mem = Crypto.X25519.Mul.X86_64.writes x.mem (pointSlot s 160 (8*4)).base
      (fun i => x.mem.readSize .q (s.rip + BitVec.ofNat 64 (0x17f0 + 8*i))) 4 := by
    rw [te.memory, tSrc]
    have ptr : (step (globalAddress 0x1581) x).regs.get .rsp = s.regs.get .rsp - 888#64 := by
      rw [tShift, Regs.get_set_ne _ _ _ _ (by decide), xSP]
    rw [ptr, point_slot_base, show (step (globalAddress 0x1581) x).mem = x.mem by rw [tShift],
      source x.mem 0x17c8 0x28 0x17f0 (by decide)]
  have vFrame (p : Val) (away : ¬ (pointSlot s 768 32).Contains p) : v.mem.read p = u.mem.read p := by
    rw [vMem]
    exact h.scalar_store_frame _ 768 _ p (by decide) away
  have wFrame (p : Val) (away : ¬ (pointSlot s 800 32).Contains p) : w.mem.read p = v.mem.read p := by
    rw [wMem]
    exact h.copy_frame _ 800 4 _ (by decide) p away
  have xFrame (p : Val) (away : ¬ (pointSlot s 96 64).Contains p) : x.mem.read p = w.mem.read p := by
    rw [xMem]
    exact h.copy_frame _ 96 8 _ (by decide) p away
  have tFrame (p : Val) (away : ¬ (pointSlot s 160 32).Contains p) : t.mem.read p = x.mem.read p := by
    rw [tMem]
    exact h.copy_frame _ 160 4 _ (by decide) p away
  have imageAvoid (off len : Nat) (fit : off+len ≤ 888) (p : Val) (hit : (linked s).Contains p) :
      ¬ (pointSlot s off len).Contains p := fun wrote =>
    h.stackCode p ⟨regionSlice_inside (stack s) (920+off) len h.stackRead.extent
      (by change _ ≤ 1808; omega) p wrote,hit⟩
  have vImage (p : Val) (hit : (linked s).Contains p) : v.mem.read p = s.mem.read p :=
    (vFrame p (imageAvoid 768 32 (by decide) p hit)).trans (hash.state.stable p hit)
  have wImage (p : Val) (hit : (linked s).Contains p) : w.mem.read p = s.mem.read p :=
    (wFrame p (imageAvoid 800 32 (by decide) p hit)).trans (vImage p hit)
  have xImage (p : Val) (hit : (linked s).Contains p) : x.mem.read p = s.mem.read p :=
    (xFrame p (imageAvoid 96 64 (by decide) p hit)).trans (wImage p hit)
  have tImage (p : Val) (hit : (linked s).Contains p) : t.mem.read p = s.mem.read p :=
    (tFrame p (imageAvoid 160 32 (by decide) p hit)).trans (xImage p hit)
  have frame (p : Val) (gen : ¬ (pointSlot s 96 96).Contains p)
      (scalars : ¬ (pointSlot s 768 64).Contains p) : t.mem.read p = u.mem.read p := by
    have avoid (off len lo total : Nat) (lower : lo ≤ off) (fit : off+len ≤ lo+total)
        (bound : lo+total ≤ 888) (outside : ¬ (pointSlot s lo total).Contains p) :
        ¬ (pointSlot s off len).Contains p := fun hit => outside
      (regionSlice_subset _ (920+off) len (920+lo) total h.stackRead.extent (by omega) (by omega)
        (by change _ ≤ 1808; omega) p hit)
    exact (tFrame p (avoid 160 32 96 96 (by decide) (by decide) (by decide) gen)).trans
      ((xFrame p (avoid 96 64 96 96 (by decide) (by decide) (by decide) gen)).trans
        ((wFrame p (avoid 800 32 768 64 (by decide) (by decide) (by decide) scalars)).trans
          (vFrame p (avoid 768 32 768 64 (by decide) (by decide) (by decide) scalars))))
  have same (off : Nat) (lo : 544 ≤ off) (hi : off+32 ≤ 640) : localWord s t off = localWord s u off :=
    h.local_slice_value off (by omega) (fun p hit => frame p
      (fun wrote => regionSlices_disjoint _ 1016 96 (920+off) 32 h.stackRead.extent
        (by omega) (by change _ ≤ 1808; omega) p ⟨wrote,hit⟩)
      (fun wrote => regionSlices_disjoint _ (920+off) 32 1688 64 h.stackRead.extent
        (by omega) (by change _ ≤ 1808; decide) p ⟨hit,wrote⟩))
  have keep (off update len : Nat) (fit : off+32 ≤ 888) (bound : update+len ≤ 888)
      (disjoint : off+32 ≤ update ∨ update+len ≤ off) (before after : Cpu)
      (effect : ∀ p, ¬ (pointSlot s update len).Contains p → after.mem.read p = before.mem.read p) :
      localWord s after off = localWord s before off := by
    apply h.local_slice_value off fit
    intro p hit
    apply effect
    intro wrote
    rcases disjoint with early | late
    · exact regionSlices_disjoint _ (920+off) 32 (920+update) len h.stackRead.extent
        (by omega) (by change _ ≤ 1808; omega) p ⟨hit,wrote⟩
    · exact regionSlices_disjoint _ (920+update) len (920+off) 32 h.stackRead.extent
        (by omega) (by change _ ≤ 1808; omega) p ⟨wrote,hit⟩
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
    exact (h.copied_local_word v.mem 800 0x1878 4 0 (by decide) (by decide) vImage wMem).trans curve.orderR2
  have gx : localWord s t 96 = 0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097 := by
    rw [keep 96 160 32 (by decide) (by decide) (by decide) x t tFrame]
    exact (h.copied_local_word w.mem 96 0x1898 8 0 (by decide) (by decide) wImage xMem).trans curve.gx
  have gy : localWord s t 128 = 0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2 := by
    rw [keep 128 160 32 (by decide) (by decide) (by decide) x t tFrame]
    exact (h.copied_local_word w.mem 96 0x1898 8 4 (by decide) (by decide) wImage xMem).trans curve.gy
  have gz : localWord s t 160 = 0x1000003d1 :=
    (h.copied_local_word x.mem 160 0x17f0 4 0 (by decide) (by decide) xImage tMem).trans
      (curve.fieldOne.trans Secp256k1LiftX.montgomery_one)
  have xs : ValueAt t.mem (pointSlot s 96 96).base = localWord s t 96 := value_at _ _
  have ys : ValueAt t.mem ((pointSlot s 96 96).base + 32#64) = localWord s t 128 := by
    rw [point_slot_shift]
    exact value_at _ _
  have zs : ValueAt t.mem ((pointSlot s 96 96).base + 64#64) = localWord s t 160 := by
    rw [point_slot_shift]
    exact value_at _ _
  have gen : pointAt t.mem (pointSlot s 96 96).base = generatorProjective := by
    unfold pointAt
    rw [xs, ys, zs, gx, gy, gz]
    exact generator_bytes
  have reduced : Secp256k1PointMul.X86_64.Reduced t.mem (pointSlot s 96 96).base := by
    constructor
    · change ValueAt t.mem (pointSlot s 96 96).base < prime
      rw [xs, gx]; decide +kernel
    · change ValueAt t.mem ((pointSlot s 96 96).base + 32#64) < prime
      rw [ys, gy]; decide +kernel
    · change ValueAt t.mem ((pointSlot s 96 96).base + 64#64) < prime
      rw [zs, gz]; decide +kernel
  refine ⟨t, _, (((widen_replay init).append (widen_replay radix)).append (widen_replay coords)).append
    (widen_replay height), ⟨?_, ⟨(tReg .rsp (by decide) (by decide)).trans hash.state.stack, te.live,
    (tReg .rbx (by decide) (by decide)).trans hash.state.output,
    (tReg .r15 (by decide) (by decide)).trans hash.state.orderPtr, tImage,
    (tReg .rbp (by decide) (by decide)).trans hash.state.verdict⟩,
    ⟨(same 544 (by decide) (by decide)).trans hash.signatureR, (same 576 (by decide) (by decide)).trans hash.signatureS,
      (same 608 (by decide) (by decide)).trans hash.digest, one, rr⟩,
    ⟨reduced, gen.symm ▸ generator_valid⟩, gen, frame⟩, ?_,
    ⟨v,w,x,⟨hash.pc,hash.state.stack,hash.state.live⟩,⟨vPC,vSP,vLive⟩,⟨wPC,wSP,we.live⟩,
      ⟨xPC,xSP,xe.live⟩,vOrder,rfl⟩⟩
  · rw [tControl.1, xPC, BitVec.add_assoc]
    rfl
  · simp only [List.length_append, parent_trace_length]
    exact preparation_step_bound

theorem Entry.prepare_stage {s u earlier : Cpu} {a : Authority} {history : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (fullFamily s.rip) a s history u)
    (hash : HashPrepared s earlier u) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ PreparedScalars s u t ∧ events.length ≤ 40 := by
  obtain ⟨t,events,replay,result,bound,_⟩ := h.prepare_stage_observed curve past hash
  exact ⟨t,events,replay,result,bound⟩

end Discv5.Imported.Secp256k1Verify.X86_64
