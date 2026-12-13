import ImportedProofs.Secp256k1PointMul.ARM64.Loop

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length writeWords_canRead)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (cells_preserved limbs_written)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Secp256k1PointAdd.ARM64 (CopyDirection CopyEffect copy32 copy_effect read_block write_block read_limbs_eq)

def Coordinate.publish (c : Coordinate) : List Arm64.Instr :=
  copy32 .sp .x19 c.offset c.offset

def Coordinate.outputRegion (c : Coordinate) (s : Arm64.State) : Region :=
  regionSlice (destination s) c.offset 32

structure PublishState {base : Word} (inv : Invocation base) (initial s : Arm64.State) (pc : Word) : Prop where
  pcAt : s.pc = pc
  live : s.status = .Running
  sp : s.sp = coreSP inv.cpu
  output : s.readReg64 .x19 = (destination inv.cpu).base
  platform : s.readReg64 .x18 = inv.cpu.readReg64 .x18
  loaded : ImagesLoaded base s.mem
  perms : ∀ p, s.mem.perm p = inv.cpu.mem.perm p
  readable : ∀ p n, inv.cpu.mem.canRead p n = true → s.mem.canRead p n = true
  spills : SpillIntact inv.cpu s.mem
  locals : ∀ p, (stack inv.cpu).Contains p → s.mem.cells p = initial.mem.cells p
  frame : ∀ p, ¬ (destination inv.cpu).Contains p → s.mem.cells p = initial.mem.cells p

theorem start_publish {base : Word} {inv : Invocation base} {s : Arm64.State}
    (state : RoundState inv s 0) : PublishState inv s s (base + 260) :=
  ⟨state.pc, state.active.live, state.active.stackAt, state.destination, state.platform,
    state.active.loaded, state.active.perms, state.active.readable, state.spilled,
    fun _ _ => rfl, fun _ _ => rfl⟩

attribute [local irreducible] runDecoded

private theorem publish_regs (c : Coordinate) :
    c.publish.all (Crypto.AES128CTR.ARM64.preservesRegisters (fun r => r == 18)) = true := by
  cases c <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem publish_one {base : Word} (inv : Invocation base) {initial s : Arm64.State} {off : Nat}
    (state : PublishState inv initial s (base + BitVec.ofNat 64 off)) (c : Coordinate)
    (checked : checkStraightLine program off c.publish = true) :
    let out := runDecoded c.publish s
    LinkedExecution (images base) s (decodedEvents c.publish s) out ∧
      PublishState inv initial out (base + BitVec.ofNat 64 (off + 24)) ∧
      readLimbs out.mem ((destination inv.cpu).base + BitVec.ofNat 64 c.offset) =
        readLimbs initial.mem ((accumulator inv.cpu).base + BitVec.ofNat 64 c.offset) ∧
      (∀ i, i ≠ c → readLimbs out.mem ((destination inv.cpu).base + BitVec.ofNat 64 i.offset) =
          readLimbs s.mem ((destination inv.cpu).base + BitVec.ofNat 64 i.offset)) := by
  let out := runDecoded c.publish s
  let src := accumulator inv.cpu
  let dst := c.outputRegion inv.cpu
  have dstValid := regionSlice_valid _ _ _ inv.outputValid c.fits
  have inside : ∀ p, dst.Contains p → (destination inv.cpu).Contains p :=
    regionSlice_inside _ _ _ inv.outputValid c.fits
  have sourceAt : s.readReg64 .sp = src.base := by
    change s.sp = (accumulator inv.cpu).base
    rw [state.sp, local_base]
    simp [coreSP, Local.offset]
  have rd : ReadBlock s.mem (s.readReg64 .sp + BitVec.ofNat 64 c.offset) := by
    rw [sourceAt]
    exact read_block (local_valid inv.stackValid .accumulator)
      (fun p hp => state.readable _ _ (inv.stackRead p (local_inside inv.stackValid _ _ hp))) _ c.fits
  have wr : WriteBlock s.mem (s.readReg64 .x19 + BitVec.ofNat 64 c.offset) := by
    rw [state.output]
    exact write_block inv.outputValid
      (fun p hp => (by simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, state.perms] using inv.outputWrite p hp))
      _ c.fits
  have eff : CopyEffect s out (s.readReg64 .sp + BitVec.ofNat 64 c.offset)
      (s.readReg64 .x19 + BitVec.ofNat 64 c.offset) :=
    copy_effect .publish c.sourceSlot c.sourceSlot s rd wr
  have live := eff.live.trans state.live
  have run := wrapper_fragment checked state.pcAt state.loaded live
  have wrote : out.mem = writeLimbs s.mem dst.base (readLimbs s.mem (src.base + BitVec.ofNat 64 c.offset)) := by
    rw [eff.memory, state.output, sourceAt]
    rfl
  have frame (p : Word) (outside : ¬dst.Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [wrote]
    exact cells_preserved _ _ _ _ (by rfl) dstValid outside
  have outsideDst (p : Word) (hp : (stack inv.cpu).Contains p) : ¬ dst.Contains p :=
    fun ht => inv.stackOutput p ⟨hp, inside _ ht⟩
  have regs := decoded_register_frame _ c.publish s (publish_regs c)
  refine ⟨run, ⟨?_, live, eff.stack.trans state.sp, eff.result.trans state.output,
    (regs.regs 18 rfl).trans state.platform,
    loaded_after run state.loaded, fun p => (run.keeps_permissions p).trans (state.perms p),
    fun p n read => linked_readable run p n (state.readable p n read),
    fun p saved => (frame p (outsideDst p (spill_inside inv.stackValid _ saved))).trans (state.spills p saved),
    fun p hp => (frame p (outsideDst p hp)).trans (state.locals p hp),
    fun p away => (frame p (fun hp => away (inside _ hp))).trans (state.frame p away)⟩, ?_, ?_⟩
  · change out.pc = _
    rw [eff.pc, state.pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  · change readLimbs out.mem dst.base = _
    rw [wrote, limbs_written]
    exact read_limbs_eq _ (local_valid inv.stackValid .accumulator) _ c.fits
      (fun p hp => state.locals p (local_inside inv.stackValid _ _ hp))
  · intro i distinct
    let other := i.outputRegion inv.cpu
    have order : c.offset + 32 ≤ i.offset ∨ i.offset + 32 ≤ c.offset := by
      cases c <;> cases i <;> first | contradiction | decide
    have apart : dst.Disjoint other := by
      rcases order with early | late
      · exact regionSlices_disjoint _ _ _ _ _ inv.outputValid early i.fits
      · exact fun p both => regionSlices_disjoint _ _ _ _ _ inv.outputValid late c.fits p both.symm
    have eq := read_limbs_eq other (regionSlice_valid _ _ _ inv.outputValid i.fits) 0
      (by change 0 + 32 ≤ 32; decide) (fun p hp => frame p (fun ht => apart p ⟨ht, hp⟩))
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using eq

def publications : List Arm64.Instr := Coordinate.x.publish ++ Coordinate.y.publish ++ Coordinate.z.publish

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem publish {base : Word} (inv : Invocation base) {s : Arm64.State} (done : RoundState inv s 0) :
    let t := runDecoded publications s
    LinkedExecution (images base) s (decodedEvents publications s) t ∧
      PublishState inv s t (base + 332) ∧
      ValueAt t.mem (destination inv.cpu).base = ValueAt s.mem (accumulator inv.cpu).base ∧
      ValueAt t.mem ((destination inv.cpu).base + 32) = ValueAt s.mem ((accumulator inv.cpu).base + 32) ∧
      ValueAt t.mem ((destination inv.cpu).base + 64) = ValueAt s.mem ((accumulator inv.cpu).base + 64) := by
  obtain ⟨rx, sx, vx, _⟩ := publish_one inv (start_publish done) .x (by decide +kernel)
  obtain ⟨ry, sy, vy, yKeeps⟩ := publish_one inv sx .y (by decide +kernel)
  obtain ⟨rz, sz, vz, zKeeps⟩ := publish_one inv sy .z (by decide +kernel)
  have paired := (rx.append ry).append rz
  dsimp only
  simp only [publications, run_append, Crypto.HMACSHA256.ARM64.decodedEvents_append]
  refine ⟨paired, sz, ?_, ?_, ?_⟩
  · have kx := congrArg Crypto.P256.ModAdd.Words.value
      ((zKeeps .x (by decide)).trans ((yKeeps .x (by decide)).trans vx))
    simpa only [Coordinate.offset, Coordinate.sourceSlot, Secp256k1PointAdd.Slot.offset,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero] using kx
  · exact congrArg Crypto.P256.ModAdd.Words.value ((zKeeps .y (by decide)).trans vy)
  · exact congrArg Crypto.P256.ModAdd.Words.value vz

end Discv5.Imported.Secp256k1PointMul.ARM64
