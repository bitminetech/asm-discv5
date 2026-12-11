import ImportedProofs.Discv5MessageDecrypt.ARM64.PrepareOpen
import ImportedProofs.Discv5MessageDecrypt.ARM64.Short
import ImportedProofs.Discv5MessageDecrypt.ARM64.Tail

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (Region CallAccess)
open Crypto.AES128CTR.ARM64 (ctrFrameLeaveEvents)
open Crypto.HMACSHA256 (EncodedByteList regionSlices_disjoint regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word)
open Crypto.AES128CTR.ARM64 (NativeReturn)

open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def openBudget (packet : ByteArray) (header : Header) : Nat :=
  let sealedCount := (sealed packet header).size
  let payload := sealedCount - 16
  let aadCount := header.associated.size
  54 + 5 * sealedCount +
    (98 + Crypto.AES128CTR.ARM64.expandBudget + Crypto.AES128CTR.ARM64.encrypt4Budget +
      AES128GHASH.ARM64.budget aadCount + AES128GHASH.ARM64.budget payload + AES128GHASH.ARM64.budget 16) +
    Crypto.AES128CTR.ARM64.ctrXorBudget payload + 32

structure NativeResult (s out : State) (capacity sealedCount : Nat) (result : Nat × Option ByteList) : Prop where
  abi : NativeReturn s out
  platform : RegisterFrame platformReserved s out
  status : out.readReg64 .x0 = BitVec.ofNat 64 result.1
  output : ∀ value, result.2 = some value → value.WellFormed ∧ value.size ≤ capacity ∧
    EncodedByteList out.mem (messageBuffer s capacity).base value
  outputFrame : ∀ p, (messageBuffer s capacity).Contains p →
    ¬(outputWrites (messageBuffer s capacity).base sealedCount result.1).Contains p →
    out.mem.read8 p = s.mem.read8 p
  outside : ∀ p, ¬(wrapperStack s).Contains p → ¬(messageBuffer s capacity).Contains p →
    out.mem.cells p = s.mem.cells p

private theorem translatePayload (result : Nat × Option ByteList) : (translateStatus result).2 = result.2 := by
  unfold translateStatus
  split <;> rfl

private theorem gcmStatusFits (key : AES128Key) (nonce : GcmIv) (cipher associated : ByteList) (capacity : Nat) :
    (gcmAD key nonce cipher associated capacity).1 < 2^64 := by
  unfold gcmAD
  split
  · decide
  · split
    · decide
    · dsimp only
      split
      · exact (show 0 < 2^64 by decide)
      · exact (show 3 < 2^64 by decide)

theorem Entry.finish_from_child {base copy gcm calls s packet header key capacity cpu returned before childTrace}
    (entry : Entry base copy gcm calls s packet header key capacity)
    (initialRun : LinkedExecution (imageAt base copy gcm calls) s before cpu)
    (staged : StagedEntry base gcm s cpu packet.bytes header)
    (childNative : LinkedExecution (imageAt base copy gcm calls) cpu childTrace returned)
    (childABI : NativeReturn cpu returned)
    (access : ∀ e ∈ childTrace, CallAccess (openScope gcm cpu capacity) (observedAccessEvent e)) :
    ∃ out events, LinkedExecution (imageAt base copy gcm calls) returned events out ∧
      events.length ≤ 11 ∧ NativeReturn s out ∧ RegisterFrame platformReserved returned out ∧ out.mem = returned.mem ∧
      out.readReg64 .x0 = (if returned.readReg64 .x0 = 3#64 then 7#64 else returned.readReg64 .x0) ∧
      events = remapEvents returned ++ ctrFrameLeaveEvents (base + 168#64) (privateStack s)
        (s.readReg64 .lr) 1312#12 := by
  have throughOpen := initialRun.append childNative
  have childPC : returned.pc = base + 156#64 := childABI.pc.trans staged.link
  have childSP : returned.sp = privateStack s := childABI.stack.trans staged.stack
  have keptSave (p : BitVec 64) (inside : (saveBuffer s).Contains p) :
      returned.mem.cells p = (frameMem s 96#64).cells p := by
    rw [← staged.saved p inside]
    apply LinkedExecution.keeps_other_cells childNative
    intro event hit written
    have exclusive := (access event hit).2.1 p written
    change (Crypto.AES128GCMAE.ARM64.callStack cpu).Contains p ∨
      (Crypto.AES128GCMAE.ARM64.outputBuffer cpu capacity).Contains p at exclusive
    rcases exclusive with childStackMem | output
    · have childContains : (childStack s).Contains p := by
        change (Crypto.HMACSHA256.stackRegion cpu.sp 1536).Contains p at childStackMem
        rw [staged.stack] at childStackMem
        exact childStackMem
      exact regionSlices_disjoint (wrapperStack s) 0 1536 2848 96 entry.stackAccess.valid
        (by decide) (show 2848 + 96 ≤ 2944 by decide) p
        ⟨child_stack_first s ▸ childContains, save_buffer_last s ▸ inside⟩
    · have outputContains : (messageBuffer s capacity).Contains p := by
        unfold Crypto.AES128GCMAE.ARM64.outputBuffer at output
        rw [staged.message] at output
        exact output
      exact entry.stackMessage p ⟨entry.save_inside p inside, outputContains⟩
  have readFrame (i : Fin 12) :
      returned.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have save := Writable.slice entry.stackAccess 2848 96 (show 2848 + 96 ≤ 2944 by decide)
    rw [← save_buffer_last] at save
    exact LinkedExecution.keeps_read throughOpen _ _ (caller_region_read _ _ save.valid save.toReadable.bytes
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega))
  have saved (i : Fin 12) :
      returned.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    have save := Writable.slice entry.stackAccess 2848 96 (show 2848 + 96 ≤ 2944 by decide)
    rw [← save_buffer_last] at save
    have known : (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val) :=
      writeWords_word s.mem (s.sp - 96#64) (fun j => s.readReg64 (savedRegister j)) 12 i.val i.isLt (by decide)
    apply Eq.trans _ known
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply keptSave
    exact caller_region_contains_offset (saveBuffer s) save.valid _ (by
      change 8 * i.val + j.val < 96
      have := i.isLt
      have := j.isLt
      omega)
  exact finish_after_open (copy := copy) (gcm := gcm) childPC childABI.running
    (throughOpen.keeps_code entry.wrapperImage) entry.live childSP entry.save_grants.2.1 readFrame saved

theorem Entry.open_native_serial {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity)
    (enough : 17 ≤ (sealed packet.bytes header).size) :
    ∃ out events, LinkedExecution (imageAt base copy gcm calls) s events out ∧
      events.length ≤ openBudget packet.bytes header ∧
      NativeResult s out capacity (sealed packet.bytes header).size (openMessage packet.bytes header key capacity) := by
  obtain ⟨cpu, before, initialRun, beforeSize, staged, _⟩ := entry.prepare_open enough
  obtain ⟨child, loans⟩ := entry.open_at_staged staged initialRun
  let scope := parentScope base copy gcm s packet.size capacity
  obtain ⟨returned, childTrace, childRun, childSize, childABI, childPlatform, status, plain, frame, access, untouched⟩ :=
    open_child (base := base) (copy := copy) (calls := calls) child loans (idle scope) before.length
  have childNative := LinkedSchedule.idle_execution childRun childABI.running
  have throughOpen := initialRun.append childNative
  have childPC : returned.pc = base + 156#64 := childABI.pc.trans staged.link
  have childSP : returned.sp = privateStack s := childABI.stack.trans staged.stack
  have keptSave (p : BitVec 64) (inside : (saveBuffer s).Contains p) :
      returned.mem.cells p = (frameMem s 96#64).cells p := by
    apply Eq.trans _ (staged.saved p inside)
    apply frame p (.inr (.inl (entry.save_inside p inside)))
    intro exclusive
    change (Crypto.AES128GCMAE.ARM64.callStack cpu).Contains p ∨
      (Crypto.AES128GCMAE.ARM64.outputBuffer cpu capacity).Contains p at exclusive
    rcases exclusive with childStackMem | output
    · have childContains : (childStack s).Contains p := by
        change (Crypto.HMACSHA256.stackRegion cpu.sp 1536).Contains p at childStackMem
        rw [staged.stack] at childStackMem
        exact childStackMem
      exact regionSlices_disjoint (wrapperStack s) 0 1536 2848 96 entry.stackAccess.valid
        (by decide) (show 2848 + 96 ≤ 2944 by decide) p
        ⟨child_stack_first s ▸ childContains, save_buffer_last s ▸ inside⟩
    · have outputContains : (messageBuffer s capacity).Contains p := by
        unfold Crypto.AES128GCMAE.ARM64.outputBuffer at output
        rw [staged.message] at output
        exact output
      exact entry.stackMessage p ⟨entry.save_inside p inside, outputContains⟩
  have readFrame (i : Fin 12) :
      returned.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have save := Writable.slice entry.stackAccess 2848 96 (show 2848 + 96 ≤ 2944 by decide)
    rw [← save_buffer_last] at save
    exact LinkedExecution.keeps_read throughOpen _ _ (caller_region_read _ _ save.valid save.toReadable.bytes
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega))
  have saved (i : Fin 12) :
      returned.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    have save := Writable.slice entry.stackAccess 2848 96 (show 2848 + 96 ≤ 2944 by decide)
    rw [← save_buffer_last] at save
    have known : (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val) :=
      writeWords_word s.mem (s.sp - 96#64) (fun j => s.readReg64 (savedRegister j)) 12 i.val i.isLt (by decide)
    apply Eq.trans _ known
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply keptSave
    exact caller_region_contains_offset (saveBuffer s) save.valid _ (by
      change 8 * i.val + j.val < 96
      have := i.isLt
      have := j.isLt
      omega)
  obtain ⟨out, final, last, finalSize, abi, finishPlatform, memory, outStatus, _⟩ :=
    finish_after_open (copy := copy) (gcm := gcm) childPC childABI.running
      (throughOpen.keeps_code entry.wrapperImage) entry.live childSP entry.save_grants.2.1 readFrame saved
  have reference := openMessage_callee key capacity (entry.matched.valid_sealed_guard enough)
  refine ⟨out, before ++ childTrace ++ final, throughOpen.append last, ?_, ⟨abi, (staged.platform.trans childPlatform).trans finishPlatform, ?_, ?_, ?_, ?_⟩⟩
  · rw [List.length_append, List.length_append]
    let payload := (sealed packet.bytes header).size - 16
    let authentication := 98 + Crypto.AES128CTR.ARM64.expandBudget + Crypto.AES128CTR.ARM64.encrypt4Budget +
      AES128GHASH.ARM64.budget header.associated.size + AES128GHASH.ARM64.budget payload + AES128GHASH.ARM64.budget 16
    change childTrace.length ≤ authentication + Crypto.AES128CTR.ARM64.ctrXorBudget payload + 32 at childSize
    change _ ≤ 54 + 5 * (sealed packet.bytes header).size + authentication +
      Crypto.AES128CTR.ARM64.ctrXorBudget payload + 32
    omega
  · rw [outStatus, status, reference]
    exact post_open_status _ (gcmStatusFits _ _ _ _ _)
  · intro value requested
    rw [reference, translatePayload] at requested
    obtain ⟨layout, fits, encoded⟩ := plain value requested
    rw [memory]
    exact ⟨layout, fits, by
      unfold Crypto.AES128GCMAE.ARM64.outputBuffer at encoded
      simpa only [staged.message, messageBuffer] using encoded⟩
  · intro p inside omitted
    have outputBase : (Crypto.AES128GCMAE.ARM64.outputBuffer cpu capacity).base =
        (messageBuffer s capacity).base := staged.message
    have cpuFrame : cpu.mem.read8 p = s.mem.read8 p := by
      have stayed := staged.frame p (fun owned => entry.stackMessage p ⟨owned, inside⟩)
      simp [Memory.read8, stayed]
    rw [memory]
    apply Eq.trans _ cpuFrame
    apply untouched p (by
      unfold Crypto.AES128GCMAE.ARM64.outputBuffer at *
      simpa only [staged.message, messageBuffer] using inside)
    simp only [reference, outputWrites, translateStatus_success] at omitted
    simpa only [outputWrites, outputBase] using omitted
  · intro p outsideStack outsideOutput
    rw [memory]
    exact (LinkedExecution.keeps_other_cells childNative p
      (fun e hit written => ((access e hit).2.1 p written).elim outsideStack outsideOutput)).trans
      (staged.frame p outsideStack)

end Discv5.MessageDecrypt.ARM64
