import ImportedProofs.Secp256k1PointAdd.ARM64.Entry

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (cells_preserved limbs_written)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

def publishCode (sourceSlot destinationSlot : Slot) := copy32 .sp .x19 sourceSlot.offset destinationSlot.offset

structure PublishState {base : Word} (inv : Invocation base) (initial s : Arm64.State) (pc : Word) : Prop where
  pcAt : s.pc = pc
  live : s.status = .Running
  sp : s.sp = (stack inv.cpu).base
  output : s.readReg64 .x19 = (destination inv.cpu).base
  platform : PlatformFrame inv.cpu s
  loaded : ImagesLoaded base s.mem
  perms : ∀ p, s.mem.perm p = inv.cpu.mem.perm p
  readable : ∀ p n, inv.cpu.mem.canRead p n = true → s.mem.canRead p n = true
  spills : SpillIntact inv.cpu s.mem
  locals : ∀ p, (stack inv.cpu).Contains p → s.mem.cells p = initial.mem.cells p
  frame : ∀ p, ¬ (destination inv.cpu).Contains p → s.mem.cells p = initial.mem.cells p

theorem start_publish {base : Word} {inv : Invocation base} {s : Arm64.State} {pc : Word}
    (body : BodyState inv s pc) (spills : SpillIntact inv.cpu s.mem) : PublishState inv s s pc :=
  ⟨body.pcAt, body.live, body.stackAt, body.destinationAt, body.platform, body.loaded, body.perms, body.readable,
    spills, fun _ _ => rfl, fun _ _ => rfl⟩

attribute [local irreducible] runDecoded

set_option maxHeartbeats 3000000 in
theorem publish_one {base : Word} (inv : Invocation base) {initial s : Arm64.State} {off : Nat}
    (state : PublishState inv initial s (base + BitVec.ofNat 64 off))
    (sourceSlot destinationSlot : Slot) (fits : destinationSlot.offset + 32 ≤ 96)
    (checked : checkStraightLine program off (publishCode sourceSlot destinationSlot) = true) :
    let out := runDecoded (publishCode sourceSlot destinationSlot) s
    LinkedExecution (images base) s (decodedEvents (publishCode sourceSlot destinationSlot) s) out ∧
      PublishState inv initial out (base + BitVec.ofNat 64 (off + 24)) ∧
      readLimbs out.mem ((destination inv.cpu).base + BitVec.ofNat 64 destinationSlot.offset) =
        readLimbs initial.mem (slotRegion inv.cpu sourceSlot).base ∧
      (∀ i, i.offset + 32 ≤ 96 → i ≠ destinationSlot →
        readLimbs out.mem ((destination inv.cpu).base + BitVec.ofNat 64 i.offset) =
          readLimbs s.mem ((destination inv.cpu).base + BitVec.ofNat 64 i.offset)) := by
  let out := runDecoded (publishCode sourceSlot destinationSlot) s
  let dst := regionSlice (destination inv.cpu) destinationSlot.offset 32
  have dstValid := regionSlice_valid _ _ _ inv.outputValid fits
  have inside : ∀ p, dst.Contains p → (destination inv.cpu).Contains p :=
    regionSlice_inside _ _ _ inv.outputValid fits
  have rd := read_block inv.stackValid
    (fun p hp => state.readable _ _ (inv.stackRead p hp))
    sourceSlot.offset (Nat.le_trans (slot_fit sourceSlot) (by change 448 ≤ 544; decide))
  have wr : Crypto.P256.ModAdd.ARM64.WriteBlock s.mem
      ((destination inv.cpu).base + BitVec.ofNat 64 destinationSlot.offset) := write_block inv.outputValid
    (fun p hp => (by simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, state.perms] using inv.outputWrite p hp))
    destinationSlot.offset fits
  have stackPtr : s.readReg64 .sp = (stack inv.cpu).base := state.sp
  have eff := copy_effect .publish sourceSlot destinationSlot s (stackPtr.symm ▸ rd) (state.output.symm ▸ wr)
  have live := eff.live.trans state.live
  have run := linked_fragment checked state.pcAt (state.loaded .wrapper) live
  have wrote : out.mem = writeLimbs s.mem dst.base (readLimbs s.mem (slotRegion inv.cpu sourceSlot).base) := by
    simpa only [CopyDirection.src, CopyDirection.dst, state.output, stackPtr, slotRegion, regionSlice] using
      (show out.mem = _ from eff.memory)
  have frame (p : Word) (outside : ¬ dst.Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [wrote]
    exact cells_preserved _ _ _ _ (by rfl) dstValid outside
  have outsideDst (p : Word) (hp : (stack inv.cpu).Contains p) : ¬ dst.Contains p :=
    fun ht => inv.stackOutput p ⟨hp, inside _ ht⟩
  refine ⟨run, ⟨?_, live, eff.stack.trans state.sp, eff.result.trans state.output,
    state.platform.trans (decoded_register_frame keepPlatform _ _ (by rfl)),
    fun i => run.keeps_code (state.loaded i), fun p => (run.keeps_permissions p).trans (state.perms p),
    fun p n read => wrote.symm ▸ writeWords_canRead _ _ _ _ _ _ (state.readable p n read),
    fun p saved => (frame p (outsideDst p (spill_inside inv.stackValid _ saved))).trans (state.spills p saved),
    fun p hp => (frame p (outsideDst p hp)).trans (state.locals p hp),
    fun p away => (frame p (fun hp => away (inside _ hp))).trans (state.frame p away)⟩, ?_, ?_⟩
  · change out.pc = _
    have next : out.pc = s.pc + 24#64 := eff.pc
    rw [next, state.pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  · change readLimbs out.mem dst.base = _
    rw [wrote, limbs_written]
    exact read_limbs_eq _ inv.stackValid _ (Nat.le_trans (slot_fit _) (by change 448 ≤ 544; decide)) state.locals
  · intro i available apart
    let other := regionSlice (destination inv.cpu) i.offset 32
    have apart : dst.Disjoint other := by
      apply slice_apart inv.outputValid fits available
      cases destinationSlot <;> cases i <;> first | exact (apart rfl).elim | decide
    have eq := read_limbs_eq other (regionSlice_valid _ _ _ inv.outputValid available) 0 (by rfl)
      (fun p hp => frame p (fun ht => apart p ⟨ht, hp⟩))
    simpa only [BitVec.add_zero] using eq

def publications := publishCode .x3 .x1 ++ publishCode .y3 .y1 ++ publishCode .z3 .z1

theorem publications_checked : checkStraightLine program 848 publications = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem publish {base : Word} (inv : Invocation base) {s : Arm64.State}
    (body : BodyState inv s (base + 848#64)) (spill : SpillIntact inv.cpu s.mem) :
    let state := runDecoded publications s
    let events := decodedEvents publications s
    LinkedExecution (images base) s events state ∧ events.length = 18 ∧
      PublishState inv s state (base + 920#64) ∧
      readLimbs state.mem (destination inv.cpu).base = readLimbs s.mem (slotRegion inv.cpu .x3).base ∧
      readLimbs state.mem ((destination inv.cpu).base + 32#64) = readLimbs s.mem (slotRegion inv.cpu .y3).base ∧
      readLimbs state.mem ((destination inv.cpu).base + 64#64) = readLimbs s.mem (slotRegion inv.cpu .z3).base := by
  obtain ⟨rx, sx, vx, _⟩ :=
    publish_one inv (start_publish body spill) .x3 .x1 (by decide) (by decide +kernel)
  obtain ⟨ry, sy, vy, yKeeps⟩ := publish_one inv sx .y3 .y1 (by decide) (by decide +kernel)
  obtain ⟨rz, sz, vz, zKeeps⟩ := publish_one inv sy .z3 .z1 (by decide) (by decide +kernel)
  have run := (rx.append ry).append rz
  simp only [publications, Crypto.Poly1305.ARM64.run_append, Crypto.HMACSHA256.ARM64.decodedEvents_append]
  refine ⟨run, ?_, sz, ?_, ?_, vz⟩
  · simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  · have kx := (zKeeps .x1 (by decide) (by decide)).trans ((yKeeps .x1 (by decide) (by decide)).trans vx)
    simpa [Slot.offset] using kx
  · exact (zKeeps .y1 (by decide) (by decide)).trans vy

end Discv5.Imported.Secp256k1PointAdd.ARM64
