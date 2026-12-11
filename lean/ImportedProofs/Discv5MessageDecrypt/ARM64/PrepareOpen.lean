import ImportedProofs.Discv5MessageDecrypt.ARM64.PrepareCopy
import ImportedProofs.Discv5MessageDecrypt.ARM64.StagedEntry

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint EncodedByteList)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

private theorem copied_keeps_register {input out : State} (same : Discv5.Copy.ARM64.kept out = Discv5.Copy.ARM64.kept input)
    (i : BitVec 5) (allowed : ¬(i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5)) :
    out.readReg64 (.gpr i) = input.readReg64 (.gpr i) := by
  have eq := congrArg (fun s : State => s.readReg64 (.gpr i)) same
  simp only [Discv5.Copy.ARM64.kept, State.readReg64, RegFile.read] at eq ⊢
  simpa only [if_neg allowed] using eq

def beforeOpenTrace (base copy gcm : BitVec 64) (s : State) (packet : ByteList) (header : Header) :
    List InstructionObservation :=
  throughCopyCallTrace base copy s ++
    copyEvents (privateStack s) (base + 132#64) (Discv5.Copy.ARM64.callTrace copy
      (payloadSlice s packet header).base (copySlice s packet header).base (sealed packet.bytes header).size) ++
    (gcmArgsTrace (base + 132#64) (privateStack s) ++ [⟨base + 152#64, gcm, privateStack s, privateStack s, []⟩])

theorem Entry.prepare_open {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity)
    (enough : 17 ≤ (sealed packet.bytes header).size) :
    ∃ cpu events, LinkedExecution (imageAt base copy gcm calls) s events cpu ∧
      events.length ≤ 43 + 5 * (sealed packet.bytes header).size ∧
      StagedEntry base gcm s cpu packet.bytes header ∧ events = beforeOpenTrace base copy gcm s packet header := by
  obtain ⟨before, beforeRun, beforeSize, prepared, exactBefore⟩ := entry.prepare_copy enough
  let input := called (readyCopy (executeGuard (startGuard s))) copy
  obtain ⟨_, _, decoded⟩ := entry.matched
  have sourceGrant (p : BitVec 64) (h : Within (Discv5.Copy.ARM64.source input) (Discv5.Copy.ARM64.size input) p) :
      (packetBuffer s packet.size).Contains p := by
    have valid : (⟨Discv5.Copy.ARM64.source input, Discv5.Copy.ARM64.size input⟩ : Region).Valid :=
      prepared.exactEntry.sourceValid
    have inSource := within_region valid p h
    change (⟨Discv5.Copy.ARM64.source input, Discv5.Copy.ARM64.size input⟩ : Region).Contains p at inSource
    rw [prepared.source, prepared.size] at inSource
    have fits : packet.offset + header.associated.size + (sealed packet.bytes header).size ≤ (packetBuffer s packet.size).bytes := by
      obtain ⟨_, _, _, dataFit⟩ := entry.packetLayout
      have headerFit := decoded.associated_bounds.2.2
      have count := decoded.sealed_size.1
      change _ ≤ packet.size
      omega
    exact regionSlice_inside _ _ _ entry.packetAccess.valid fits _ inSource
  have destGrant (p : BitVec 64) (h : Within (Discv5.Copy.ARM64.destination input) (Discv5.Copy.ARM64.size input) p) :
      (sealedBuffer s).Contains p := by
    have valid : (⟨Discv5.Copy.ARM64.destination input, Discv5.Copy.ARM64.size input⟩ : Region).Valid :=
      prepared.exactEntry.outputValid
    have inDest := within_region valid p h
    change (⟨Discv5.Copy.ARM64.destination input, Discv5.Copy.ARM64.size input⟩ : Region).Contains p at inDest
    rw [prepared.dest, prepared.size] at inDest
    have scratch := Writable.slice entry.stackAccess 1536 1304 (show 1536 + 1304 ≤ 2944 by decide)
    rw [← sealed_buffer_middle] at scratch
    have fits : 24 + (sealed packet.bytes header).size ≤ (sealedBuffer s).bytes := by
      have := decoded.sealed_size.2
      change 24 + (sealed packet.bytes header).size ≤ 1304
      omega
    exact regionSlice_inside _ _ _ scratch.valid fits _ inDest
  have destStack (p : BitVec 64) (h : Within (Discv5.Copy.ARM64.destination input) (Discv5.Copy.ARM64.size input) p) :
      (wrapperStack s).Contains p :=
    regionSlice_inside _ _ _ entry.stackAccess.valid (show 1536 + 1304 ≤ 2944 by decide) p
      (sealed_buffer_middle s ▸ destGrant p h)
  obtain ⟨copied, copyTrace, copiedTrace, copiedDone, copiedRun, count, bound, kept, copiedBytes, _, copiedFrame, exactCopy⟩ :=
    copy_call (base := base) (gcm := gcm) (calls := calls)
      (scope := parentScope base copy gcm s packet.size capacity) prepared.exactEntry
      (fun p h => .inl (.inr (.inr (.inr (.inr (.inl (within_region entry.copyValid p (prepared.pc ▸ h))))))))
      (fun p h => .inl (.inr (.inr (.inl (sourceGrant p h)))))
      (fun p h => .inl (destStack p h))
  rw [prepared.pc] at copiedRun
  have throughCopy := beforeRun.append copiedRun
  have copiedPC : copied.pc = base + 132#64 := copiedDone.2.1.trans prepared.link
  have copiedStack : copied.sp = privateStack s := (congrArg State.sp kept).trans prepared.stack
  have copiedKey : copied.readReg64 .x20 = s.readReg64 .x1 :=
    (copied_keeps_register kept 20#5 (by decide)).trans prepared.key
  have copiedHeader : copied.readReg64 .x19 = s.readReg64 .x0 :=
    (copied_keeps_register kept 19#5 (by decide)).trans prepared.nonceAAD
  have copiedMessage : copied.readReg64 .x22 = s.readReg64 .x3 :=
    (copied_keeps_register kept 22#5 (by decide)).trans prepared.message
  have encoded : EncodedByteList copied.mem (privateStack s) (sealedList packet.bytes header) := by
    let stage := executeGuard (startGuard s)
    have ge : stage.sp = privateStack s := prepared.stack
    rw [← ge]
    apply sealed_input_encoded entry.matched _ prepared.size _ prepared.memories copiedBytes prepared.sourceByte copiedFrame
    · rw [prepared.dest]
      change privateStack s + 24#64 = stage.sp + 24#64
      rw [ge]
    · have bound := (entry.prelude)
      obtain ⟨_, _, _, _, _, _, actual, _, _⟩ := bound
      exact actual
  obtain ⟨args, argsRun, argsSize, exactArgs⟩ := enter_gcm entry.relocations copiedPC
    (throughCopy.keeps_code entry.wrapperImage) copiedDone.2.2
  let callee := called (readyGcm copied) gcm
  have link : callee.readReg64 .lr = base + 156#64 := by
    change copied.pc + 20#64 + 4#64 = _
    rw [copiedPC]
    bv_omega
  have beforeSize' : (before ++ copiedTrace ++ args).length ≤ 43 + 5 * (sealed packet.bytes header).size := by
    rw [prepared.size] at bound
    rw [List.length_append, List.length_append, count, argsSize]
    omega
  refine ⟨callee, before ++ copiedTrace ++ args, throughCopy.append argsRun, beforeSize', ?_, ?_⟩
  have argumentFrame := platform_gcm copied
  rw [gcm_arguments_effect] at argumentFrame
  have platform := ((prepared.platform.trans (platform_copy_return kept)).trans argumentFrame).trans (platform_called _ gcm)
  refine ⟨rfl, link, copiedDone.2.2, copiedStack, copiedKey, ?_, copiedStack, ?_, copiedMessage, platform,
    encoded, ?_, ?_⟩
  · change copied.readReg64 .x19 + 16#64 = _
    rw [copiedHeader]
  · change copied.readReg64 .x19 + 528#64 = _
    rw [copiedHeader]
  · intro p outside
    exact (copiedFrame p (fun h => outside (destStack p h))).trans (prepared.frame p outside)
  · intro p inside
    have apart : ¬Within (Discv5.Copy.ARM64.destination input) (Discv5.Copy.ARM64.size input) p := by
      intro written
      exact regionSlices_disjoint (wrapperStack s) 1536 1304 2848 96 entry.stackAccess.valid
        (by decide) (show 2848 + 96 ≤ 2944 by decide) p
        ⟨sealed_buffer_middle s ▸ destGrant p written, save_buffer_last s ▸ inside⟩
    exact (copiedFrame p apart).trans (prepared.saved p inside)

  · rw [exactBefore, exactCopy, exactArgs, copiedPC, copiedStack, prepared.pc, prepared.link,
      prepared.stack, prepared.size, beforeOpenTrace]
    rw [← prepared.dest, ← prepared.source]
    rfl

end Discv5.MessageDecrypt.ARM64
