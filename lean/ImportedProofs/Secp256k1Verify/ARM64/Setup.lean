import ImportedProofs.Secp256k1Verify.ARM64.PrepareConstants
import ImportedProofs.Secp256k1Verify.ARM64.ComputeScalars

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Secp256k1LiftX (ProjectivePoint montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint outputRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

theorem Entry.slotKeeps {s t u : State} (h : Entry s) (sp : t.sp = s.sp - 928#64)
    (sameSP : u.sp = t.sp) (off : Nat) (fit : off + 32 ≤ 832)
    (same : ∀ p, (localSlot s off 32).Contains p → u.mem.cells p = t.mem.cells p) :
    readLimbs u.mem (u.sp + BitVec.ofNat 64 off) = readLimbs t.mem (t.sp + BitVec.ofNat 64 off) := by
  have hold := read_limbs_on (h.localSlotValid off 32 fit) same 0 (by change 0 + 32 ≤ 32; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, local_slot_base sp] at hold
  rwa [sameSP]

structure Prepared (s out : State) (p : ProjectivePoint) : Prop where
  pc : out.pc = s.pc + 0x1b8#64
  state : ScalarState s out (localScalar out)
  inputs : ScalarInputs (localScalar out) (inputR s) (inputS s) (inputHash s)
  generatorX : (readLimbs out.mem (out.sp + 96#64)).value =
    (readLimbs s.mem (s.pc + 0x1318#64)).value
  generatorY : (readLimbs out.mem (out.sp + 128#64)).value =
    (readLimbs s.mem (s.pc + 0x1338#64)).value
  generatorZ : (readLimbs out.mem (out.sp + 160#64)).value = 0x1000003d1
  key : returnedPoint (liftState s) out = montgomeryPoint p

theorem Entry.setup {s t : State} {p : ProjectivePoint} {events : List InstructionObservation}
    (h : Entry s) (run : LinkedExecution (images s.pc) s events t)
    (saved : HashSaved s t p) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length = 31 ∧
      Prepared s out p ∧ tail = Crypto.HMACSHA256.ARM64.decodedEvents
        (storeOne ++ copyOrderR2 ++ copyGenerator) t ∧
      out = runDecoded (storeOne ++ copyOrderR2 ++ copyGenerator) t := by
  obtain ⟨oneTail, one, oneRun, oneLen, onePC, sr, oneValue, oneTrace, oneEnd⟩ :=
    h.oneSetup run saved.pc saved.stack saved.live saved.frame
  have oneSP := sr.stack.trans saved.stack
  have oneTable := sr.modulus.trans saved.orderRecord
  obtain ⟨r2Tail, r2, r2Run, r2Len, r2PC, rr, r2Value, r2Trace, r2End⟩ :=
    h.r2Setup oneRun onePC oneSP sr.live oneTable sr.frame
  have r2SP := rr.stack.trans oneSP
  obtain ⟨genTail, out, genRun, genLen, genPC, gr, genTrace, genEnd⟩ :=
    h.generatorSetup r2Run r2PC r2SP rr.live rr.frame
  obtain ⟨oneWords, oneMem⟩ := sr.memory
  obtain ⟨r2Words, r2Mem⟩ := rr.memory
  have preservedEarlier (slot : ScalarSlot) (before : slot.offset + 32 ≤ 768) (after : 192 ≤ slot.offset) :
      localScalar out slot = localScalar t slot := by
    have keepOne := h.localWriteKeeps saved.stack sr.stack 768 slot.offset (by decide)
      slot.fits (.inr before) oneWords oneMem
    have keepR2 := h.localWriteKeeps oneSP rr.stack 800 slot.offset (by decide)
      slot.fits (.inr (by omega)) r2Words r2Mem
    have keepGen := h.slotKeeps r2SP gr.stack slot.offset slot.fits (fun q hit =>
      gr.memory q (fun generator => regionSlices_disjoint _ 1024 96 (928 + slot.offset) 32
        h.stackGrant.toReadable.valid (by omega) (by change 928 + slot.offset + 32 ≤ 1856; omega)
        q ⟨generator, hit⟩))
    exact (congrArg Crypto.P256.ModAdd.Words.value keepGen).trans
      ((congrArg Crypto.P256.ModAdd.Words.value keepR2).trans (congrArg Crypto.P256.ModAdd.Words.value keepOne))
  have readGen (off : Nat) (fit : off + 32 ≤ 832) (later : 192 ≤ off) :=
    h.slotKeeps r2SP gr.stack off fit (fun q hit =>
      gr.memory q (fun generator => regionSlices_disjoint _ 1024 96 (928 + off) 32
        h.stackGrant.toReadable.valid (by omega) (by change 928 + off + 32 ≤ 1856; omega)
        q ⟨generator, hit⟩))
  have keyFrame q (inside : (outputRegion (liftState s)).Contains q) : out.mem.cells q = t.mem.cells q := by
    have key := inside
    rw [h.liftPoint] at key
    have outMem := gr.memory q (fun hit => regionSlices_disjoint _ 928 96 1024 96 h.stackGrant.toReadable.valid
      (by decide) (by decide : 1024 + 96 ≤ 1856) q ⟨key, hit⟩)
    have oneKeep : ¬ (localSlot s 768 32).Contains q := fun hit =>
      regionSlices_disjoint _ 928 96 1696 32 h.stackGrant.toReadable.valid
        (by decide) (by decide : 1696 + 32 ≤ 1856) q ⟨key, hit⟩
    have r2Keep : ¬ (localSlot s 800 32).Contains q := fun hit =>
      regionSlices_disjoint _ 928 96 1728 32 h.stackGrant.toReadable.valid
        (by decide) (by decide : 1728 + 32 ≤ 1856) q ⟨key, hit⟩
    rw [outMem, r2Mem, h.writeLocalFrame oneSP 800 (by decide) _ q r2Keep,
      oneMem, h.writeLocalFrame saved.stack 768 (by decide) _ q oneKeep]
  let all := oneTail ++ r2Tail ++ genTail
  refine ⟨all, out, ?_, ?_, ⟨genPC, ⟨gr.stack.trans r2SP, gr.live,
      gr.output.trans (rr.output.trans (sr.output.trans saved.destination)), gr.modulus.trans (rr.modulus.trans oneTable),
      fun _ => rfl, gr.frame⟩, ?_, gr.x, gr.y, gr.z.trans (h.fieldOneOriginal), (h.keyMemChange keyFrame).trans saved.key⟩, ?_, ?_⟩
  · simpa only [all, List.append_assoc] using genRun
  · dsimp only [all]
    rw [List.length_append, List.length_append, oneLen, r2Len, genLen]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (preservedEarlier .signatureR (by decide) (by decide)).trans saved.r
    · exact (preservedEarlier .signatureS (by decide) (by decide)).trans saved.sValue
    · exact (preservedEarlier .digest (by decide) (by decide)).trans saved.hash
    · have keep := h.localWriteKeeps oneSP rr.stack 800 768 (by decide) (by decide) (by decide)
        r2Words r2Mem
      exact (congrArg Crypto.P256.ModAdd.Words.value (readGen 768 (by decide) (by decide))).trans
        ((congrArg Crypto.P256.ModAdd.Words.value keep).trans oneValue)
    · exact (congrArg Crypto.P256.ModAdd.Words.value (readGen 800 (by decide) (by decide))).trans r2Value
  · dsimp only [all]
    rw [Crypto.HMACSHA256.ARM64.decodedEvents_append, Crypto.HMACSHA256.ARM64.decodedEvents_append,
      Crypto.Poly1305.ARM64.run_append, ← oneEnd, ← r2End, oneTrace, r2Trace, genTrace]
  · rw [Crypto.Poly1305.ARM64.run_append, Crypto.Poly1305.ARM64.run_append, ← oneEnd, ← r2End]
    exact genEnd

end Discv5.Imported.Secp256k1Verify.ARM64
