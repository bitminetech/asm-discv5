import ImportedProofs.Discv5PacketDecode.ARM64.BorrowView
import ImportedProofs.Discv5MessageDecrypt.ARM64.OpenCall
import ImportedProofs.Discv5MessageDecrypt.ARM64.PermissionReplay
import Reference.Discv5PacketDecodeBounds

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow encoded_of_refines)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000

theorem HeaderEncoding.replay {base copy ctr loadBE : Addr} {s : State}
    {extent : Nat} {native actual : Memory} {h : Header}
    (serial : HeaderEncoding native (headerBuffer s).base h) (bounds : h.Bounds)
    (valid : (headerBuffer s).Valid)
    (refines : PermissionRefines (scope base copy ctr loadBE s extent).protected native actual) :
    HeaderEncoding actual (headerBuffer s).base h := by
  let buf := headerBuffer s
  have held (p : Addr) (inside : buf.Contains p) :
      (scope base copy ctr loadBE s extent).protected p := .inr (.inl inside)
  have octet (i : Nat) (fit : i < 1064) :
      actual.read8 (buf.base + BitVec.ofNat 64 i) = native.read8 (buf.base + BitVec.ofNat 64 i) :=
    (refines.octets _ (held _ (caller_region_contains_offset buf valid i fit))).symm
  have offset (i j : Nat) (fit : i + j < 1064) :
      actual.read8 (buf.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
        native.read8 (buf.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact octet _ fit
  have word (i : Nat) (fit : i + 8 ≤ 1064) :
      actual.read64 (buf.base + BitVec.ofNat 64 i) = native.read64 (buf.base + BitVec.ofNat 64 i) := by
    have eq (j : Nat) (bound : j < 8) := offset i j (by omega)
    simp only [Memory.read64, eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide),
      eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]
    have first := eq 0 (by decide)
    simp only [BitVec.add_zero] at first
    simpa only [BitVec.add_zero] using congrArg (fun byte => _ ++ byte) first
  have bytes (i : Nat) (xs : List UInt8) (fit : i + xs.length ≤ 1064)
      (encoded : Bytes native (buf.base + BitVec.ofNat 64 i) xs) :
      Bytes actual (buf.base + BitVec.ofNat 64 i) xs := fun j jFit =>
    (offset i j (by omega)).trans (encoded j jFit)
  have list (i length : Nat) (payload : ByteArray) (fit : i + length ≤ 1064)
      (header : 24 ≤ length) (count : payload.size ≤ length - 24)
      (encoded : EncodedByteList native (buf.base + BitVec.ofNat 64 i) ⟨length, 24, payload⟩) :
      EncodedByteList actual (buf.base + BitVec.ofNat 64 i) ⟨length, 24, payload⟩ := by
    have well : (⟨length, 24, payload⟩ : ByteList).WellFormed := by
      change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ length ∧ payload.size ≤ length - 24
      exact ⟨by decide, by decide, header, count⟩
    exact encoded_of_refines (span := regionSlice buf i length) encoded well (Nat.le_refl _)
      (regionSlice_valid buf i length valid fit)
      (fun p h => held p (regionSlice_inside buf i length valid fit p h)) refines
  have associatedCount : (⟨h.associated.toArray⟩ : ByteArray).size ≤ 536 - 24 := by
    change h.associated.toArray.size ≤ _
    rw [List.size_toArray]
    exact bounds.1
  refine ⟨?_, bytes 16 _ (by simp) serial.nonce, (word 32 (by decide)).trans serial.flag,
    ?_, ?_, list 528 536 _ (by decide) (by decide) associatedCount serial.associated⟩
  · have iv : Bytes native (buf.base + BitVec.ofNat 64 0) h.maskingIv.toList := by
      simpa only [BitVec.add_zero] using serial.iv
    simpa only [BitVec.add_zero] using bytes 0 _ (by simp) iv
  · have source := serial.authentication
    have authBounds := bounds.2
    cases shape : h.authdata with
    | message id =>
      rw [shape] at source
      exact bytes 40 _ (by simp) source
    | whoareyou nonce seq =>
      rw [shape] at source
      exact ⟨bytes 72 _ (by simp) source.1, (word 88 (by decide)).trans source.2⟩
    | handshake id sig key record =>
      rw [shape] at source authBounds
      change sig.size = 64 ∧ key.size = 33 ∧ record.size ≤ 300 at authBounds
      exact ⟨bytes 40 _ (by simp) source.1,
        bytes 96 _ (by simpa only [Array.length_toList, ByteArray.size] using
          (show 96 + sig.size ≤ 1064 by omega)) source.2.1,
        bytes 160 _ (by simpa only [Array.length_toList, ByteArray.size] using
          (show 160 + key.size ≤ 1064 by omega)) source.2.2.1,
        list 200 324 _ (by decide) (by decide) authBounds.2.2 source.2.2.2⟩
  · have source := serial.emptyRecord
    cases shape : h.authdata with
    | message =>
      rw [shape] at source
      exact list 200 324 _ (by decide) (by decide) (by decide) source
    | whoareyou =>
      rw [shape] at source
      exact list 200 324 _ (by decide) (by decide) (by decide) source
    | handshake => trivial

structure ScheduledResult (s t : State) (value : Option Header) : Prop where
  returnPC : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  result : t.readReg64 .x0 = returnStatus value
  calleeSaved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  encoded : ∀ header, value = some header → HeaderEncoding t.mem (s.readReg64 .x2) header

theorem Entry.scheduled {base copy ctr loadBE calls s packet nodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (copyPlaced : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (bePlaced : (⟨loadBE, 32⟩ : Region).Disjoint (imageRegion base))
    (env : BorrowEnvironment (scope base copy ctr loadBE s packet.size) (fun _ => True)) (tick : Nat) :
    let loan := scope base copy ctr loadBE s packet.size
    ∃ out events, LinkedSchedule (imageAt base copy ctr loadBE calls) env tick s events out ∧
      events.length ≤ decodeBudget packet ∧ ScheduledResult s out (reference nodeId packet.bytes) ∧
      (∀ e ∈ events, CallAccess loan (observedAccessEvent e)) ∧
      (∀ p, loan.protected p → ¬loan.exclusive p → out.mem.cells p = s.mem.cells p) ∧
      CompleteTrace base copy ctr loadBE (projected base copy ctr loadBE s packet.size) packet nodeId events := by
  let loan := scope base copy ctr loadBE s packet.size
  let v := projected base copy ctr loadBE s packet.size
  have same : CPUProjection v = CPUProjection s := by cases s; rfl
  have child : ChildBorrow loan loan := ⟨fun _ => id, fun _ => id⟩
  obtain ⟨serial, events, run, size, result, trace⟩ := entry.project.complete copyPlaced bePlaced
  have permissions := projected_scoped base copy ctr loadBE s packet.size
  obtain ⟨out, scheduled, registers, memory, frame⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined run child env permissions tick s same entry.refines
  have register (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    have eq := congrArg (fun state : State => state.readReg64 r) registers.symm
    simpa only [projection_read64] using eq
  exact ⟨out, events, scheduled, size, ⟨(congrArg State.pc registers).symm.trans result.returnPC,
    (congrArg State.sp registers).symm.trans result.stack,
    (congrArg State.status registers).symm.trans result.live,
    (register _).trans result.result, fun i => (register _).trans (result.calleeSaved i),
    fun h eq => (result.encoded h eq).replay (reference_bounds eq) entry.headerAccess.valid memory⟩,
    run.borrowed_accesses permissions, frame, trace⟩

theorem Entry.scheduled_public {base copy ctr loadBE calls s t packet nodeId}
    (left : Entry base copy ctr loadBE calls s packet nodeId)
    (right : Entry base copy ctr loadBE calls t packet nodeId) (same : SameInput s t)
    (copyPlaced : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (bePlaced : (⟨loadBE, 32⟩ : Region).Disjoint (imageRegion base))
    (leftEnv : BorrowEnvironment (scope base copy ctr loadBE s packet.size) (fun _ => True))
    (rightEnv : BorrowEnvironment (scope base copy ctr loadBE t packet.size) (fun _ => True))
    (leftTick rightTick : Nat) :
    ∃ outA outB events,
      LinkedSchedule (imageAt base copy ctr loadBE calls) leftEnv leftTick s events outA ∧
      LinkedSchedule (imageAt base copy ctr loadBE calls) rightEnv rightTick t events outB ∧
      ScheduledResult s outA (reference nodeId packet.bytes) ∧
      ScheduledResult t outB (reference nodeId packet.bytes) := by
  obtain ⟨outA, eventsA, runA, _, resultA, _, _, traceA⟩ := left.scheduled copyPlaced bePlaced leftEnv leftTick
  obtain ⟨outB, eventsB, runB, _, resultB, _, _, traceB⟩ := right.scheduled copyPlaced bePlaced rightEnv rightTick
  have publicGeometry : SameInput (projected base copy ctr loadBE s packet.size)
      (projected base copy ctr loadBE t packet.size) := by
    cases s
    cases t
    exact ⟨same.stack, same.packet, same.nodeId, same.header, same.continuation⟩
  have identical := traceA.public traceB publicGeometry
  exact ⟨outA, outB, eventsA, runA, identical ▸ runB, resultA, resultB⟩

end Discv5.PacketDecode.ARM64
