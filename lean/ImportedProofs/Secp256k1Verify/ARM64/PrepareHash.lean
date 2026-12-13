import ImportedProofs.Secp256k1Verify.ARM64.SignatureReturn
import ImportedProofs.Secp256k1Verify.ARM64.PrepareCode
import ImportedProofs.Secp256k1Verify.ARM64.CallAdmission

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Kzg.FrFromDigest (digestWords digest_words_value digestValue digestAt reverse_load_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_be_limbs_on)
open Secp256k1LiftX (ProjectivePoint liftX montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def inputHash (s : State) : Nat :=
  readBigEndian (AES128GHASH.RV64.octets s.mem (s.readReg64 .x1) 32)

theorem inputHash_words (s : State) : (digestWords s.mem (s.readReg64 .x1)).value = inputHash s := by
  rw [digest_words_value]
  simp only [digestValue, digestAt, Vector.toList_mk, EthLib.Base.ByteOrder.ofBE_eq_foldl, readBigEndian, inputHash]

structure ReadHash (s t : State) : Prop where
  limbs : loadedLimbs t = digestWords s.mem (s.readReg64 .x20)
  output : t.readReg64 .x22 = s.readReg64 .x22
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26
  pc : t.pc = s.pc + 24#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status

open Arm64 in
set_option linter.unusedSimpArgs false in
theorem read_hash (s : State) (readable : FourWords s (s.readReg64 .x20)) :
    ReadHash s (runDecoded (loadBE .x20) s) := by
  obtain ⟨a, b, c, d⟩ := readable
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at a b c d
  constructor <;> simp (config := {decide := true}) [loadBE, runDecoded, execInstWithSvc,
    execLdp, execDataProc1, State.writeReg, State.readReg, State.readReg64, State.writeReg64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, State.advancePC, RegFile.write, RegFile.read, Reg.x9, Reg.x10, Reg.x11,
    Reg.x12, Reg.x20, a, b, c, d, BitVec.add_assoc, loadedLimbs, Crypto.Kzg.FrFromDigest.digestWords,
    reverse_load_word]

structure HashSaved (s t : State) (point : ProjectivePoint) : Prop where
  pc : t.pc = s.pc + 0x13c#64
  stack : t.sp = s.sp - 928#64
  live : t.status = .Running
  destination : t.readReg64 .x22 = s.readReg64 .x3
  orderRecord : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset
  r : (readLimbs t.mem (t.sp + 544#64)).value = inputR s
  sValue : (readLimbs t.mem (t.sp + 576#64)).value = inputS s
  hash : (readLimbs t.mem (t.sp + 608#64)).value = inputHash s % order
  key : returnedPoint (liftState s) t = montgomeryPoint point
  frame : BodyFrame s t

def PrepareHashTrace (s out : State) (events : List InstructionObservation) : Prop :=
  ∃ loaded reduced, loaded = runDecoded (loadBE .x20) s ∧
    reduced = runDecoded reduceOrder loaded ∧ out = runDecoded (storeScalar 608) reduced ∧
    events = decodedEvents (loadBE .x20) s ++
        (decodedEvents reduceOrder loaded ++ decodedEvents (storeScalar 608) reduced) ∧
    reduced.pc = s.pc + 64#64 ∧ reduced.sp = s.sp ∧
    loaded.status = .Running ∧ reduced.status = .Running

theorem Entry.prepare_hash {s t : State} {point : ProjectivePoint} {events : List InstructionObservation}
    (h : Entry s) (admitted : AdmittedScalars s t point) (path : LinkedExecution (images s.pc) s events t) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length = 19 ∧ HashSaved s out point ∧ PrepareHashTrace t out tail := by
  let u := runDecoded (loadBE .x20) t
  have read : FourWords t (t.readReg64 .x20) := by
    rw [admitted.pointers.hash]
    have g := readable_on h.hashGrant (fun p hp => admitted.frame.external p (fun st => h.stackHash p ⟨st,hp⟩))
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      four_words g 0 (by change 0 + 32 ≤ 32; decide)
  have loaded : ReadHash t u := read_hash t read
  have readPath := fragment hash_load_checked admitted.pc (path.keeps_code (h.code .verify))
    (loaded.live.trans admitted.live)
  have atReduce : u.pc = s.pc + 0x108#64 := by rw [loaded.pc, admitted.pc, BitVec.add_assoc]; rfl
  have frame1 : BodyFrame s u := admitted.frame.transfer (fun p _ => by rw [loaded.memory])
  have regionRead : FourWords u (u.readReg64 .x26) := by
    rw [loaded.orderPtr, admitted.pointers.order]
    exact four_words (readable_on h.imageGrant (h.linkedCells frame1)) orderRecordOffset
      (by decide : orderRecordOffset + 32 ≤ 0x1418)
  have orderValue : (readLimbs u.mem (u.readReg64 .x26)).value = order := by
    rw [loaded.orderPtr, admitted.pointers.order]
    exact h.orderAt frame1
  let v := runDecoded reduceOrder u
  have reduced : Reduced u v := reduce_order u regionRead orderValue
  have reducePath := fragment hash_reduce_checked atReduce ((path.append readPath).keeps_code (h.code .verify))
    (reduced.live.trans (loaded.live.trans admitted.live))
  have atStore : v.pc = s.pc + 0x130#64 := by rw [reduced.pc, atReduce, BitVec.add_assoc]; rfl
  have sp := reduced.stack.trans (loaded.stack.trans admitted.stack)
  have beforeStore := path.append (readPath.append reducePath)
  let out := runDecoded (storeScalar 608) v
  have saved : StoredScalar v out 608 := store_scalar v 608 (by decide)
    (h.localWrite beforeStore sp 608 (by decide))
  have savePath := fragment hash_save_checked atStore (beforeStore.keeps_code (h.code .verify))
    (saved.live.trans (reduced.live.trans (loaded.live.trans admitted.live)))
  have beforeMemory : v.mem = t.mem := reduced.memory.trans loaded.memory
  have beforeSP : v.sp = t.sp := reduced.stack.trans loaded.stack
  have scalarR := h.localWriteKeeps sp saved.stack 608 544 (by decide) (by decide) (by decide) (loadedLimbs v) saved.memory
  have scalarS := h.localWriteKeeps sp saved.stack 608 576 (by decide) (by decide) (by decide) (loadedLimbs v) saved.memory
  have keyCells p (hp : (Secp256k1LiftX.ARM64.outputRegion (liftState s)).Contains p) :
      out.mem.cells p = t.mem.cells p := by
    rw [saved.memory]
    refine (h.writeLocalFrame sp 608 (by decide) (loadedLimbs v) p ?_).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) beforeMemory)
    intro hit
    exact Crypto.HMACSHA256.regionSlices_disjoint _ 928 96 1536 32 h.stackGrant.toReadable.valid
      (by decide) (by decide : 1536 + 32 ≤ 1856) p ⟨h.liftPoint ▸ hp, hit⟩
  have readBytes := read_be_limbs_on h.hashGrant.valid
    (fun p hp => admitted.frame.external p (fun st => h.stackHash p ⟨st, hp⟩)) 0
    (by change 0 + 32 ≤ 32; decide)
  have digest : (loadedLimbs u).value = inputHash s := by
    rw [loaded.limbs, admitted.pointers.hash]
    have value := congrArg Words.value readBytes
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at value
    change (digestWords t.mem (s.readReg64 .x1)).value = (digestWords s.mem (s.readReg64 .x1)).value at value
    rw [inputHash_words] at value
    exact value
  have frame2 : BodyFrame s v := frame1.transfer (fun p _ => by rw [reduced.memory])
  have frame := frame2.afterLocalStore h sp 608 (by decide) (loadedLimbs v) saved.memory
  refine ⟨decodedEvents (loadBE .x20) t ++ (decodedEvents reduceOrder u ++ decodedEvents (storeScalar 608) v),
    out, path.append (readPath.append (reducePath.append savePath)), ?_, ⟨?_, saved.stack.trans sp,
    saved.live.trans (reduced.live.trans (loaded.live.trans admitted.live)),
    saved.output.trans (reduced.output.trans (loaded.output.trans admitted.pointers.output)),
    saved.order.trans (reduced.orderPtr.trans (loaded.orderPtr.trans admitted.pointers.order)),
    ?_, ?_, ?_, (h.keyMemChange keyCells).trans admitted.key, frame⟩,
    ⟨u, v, rfl, rfl, rfl, rfl, ?_, beforeSP, loaded.live.trans admitted.live,
      reduced.live.trans (loaded.live.trans admitted.live)⟩⟩
  · rw [List.length_append, List.length_append, decodedEvents_length, decodedEvents_length, decodedEvents_length]
    rfl
  · rw [saved.pc, atStore, BitVec.add_assoc]; rfl
  · rw [scalarR, beforeMemory, beforeSP]; exact admitted.savedR
  · rw [scalarS, beforeMemory, beforeSP]; exact admitted.savedS
  · rw [saved.stack, saved.memory, Crypto.P256.ModPow.ARM64.limbs_written, reduced.value, digest]
  · rw [reduced.pc, loaded.pc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1Verify.ARM64
