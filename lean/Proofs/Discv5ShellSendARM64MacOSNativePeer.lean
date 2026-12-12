import Proofs.Discv5ShellSendARM64MacOSPeerEval
import Proofs.Discv5ShellCloseARM64MacOSLoader

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 write64_bytes wordBytes offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same canRead_same write32_bytes word32Bytes)
open Discv5.StoreBE.ARM64 (writeBytes_commute_patch)
open Discv5.ShellSend.ARM64.Windows (permPatch cellsPatch)

set_option maxRecDepth 7000

theorem gotSample (base : Address) (loader : Loader) (name : Import) (u : State)
    (readable : u.mem.canRead (gotSlot base name) 8 = true)
    (bound : u.mem.read64 (gotSlot base name) = loader.api name) :
    let current := stubPage base name u
    (program base).evalInst (stubInstructions name)[1]! current =
      ((current.writeReg64 (.gpr 16) (loader.api name)).setPC (sitePC (stubPC base name) 2)) := by
  let current := stubPage base name u
  have permit : current.mem.canRead (current.readReg64 (.gpr 16) + slotOffset name) 8 = true := readable
  change (program base).evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (slotOffset name))) current = _
  have retired : (program base).evalInst
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (slotOffset name))) current = _ :=
    Discv5.IPLAN.ARM64.ldr64_effect base current 16 16 (slotOffset name) permit
  rw [retired]
  change (current.writeReg64 (.gpr 16) (u.mem.read64 (gotSlot base name))).setPC
    (sitePC (stubPC base name) 1 + 4#64) = _
  rw [bound, show sitePC (stubPC base name) 1 + 4#64 = sitePC (stubPC base name) 2 by simp [sitePC, BitVec.add_assoc]]

private theorem readBytesPatch (m : Memory) (first a : Address) (b : BitVec 8) (n : Nat)
    (apart : ∀ i < n, first + BitVec.ofNat 64 i ≠ a) :
    readBytes (m.write8 a b) first n = readBytes m first n := by
  apply List.map_congr_left
  intro i hi
  simp only [Memory.read8, cellsPatch m a first b n apart i (List.mem_range.mp hi)]

theorem transferredPatch (c : Completion) (s : State) (a : Address) (b : BitVec 8)
    (payload : ∀ i < (arguments s).payloadLength.toNat, (arguments s).payloadAddress + BitVec.ofNat 64 i ≠ a)
    (destination : ∀ i < (arguments s).destinationLength.toNat,
      (arguments s).destinationAddress + BitVec.ofNat 64 i ≠ a) :
    transferred c (patch s a b) = transferred c s := by
  change SendEffect.mk (arguments s)
      (readBytes (s.mem.write8 a b) (arguments s).payloadAddress (arguments s).payloadLength.toNat)
      (readBytes (s.mem.write8 a b) (arguments s).destinationAddress (arguments s).destinationLength.toNat) c = _
  rw [readBytesPatch _ _ _ _ _ payload, readBytesPatch _ _ _ _ _ destination]
  rfl

theorem sendReturnPatch (loader : Loader) (env : Environment) (s : State) (a : Address) (b : BitVec 8)
    (tls : ∀ i < 4, loader.threadErrno + BitVec.ofNat 64 i ≠ a)
    (legacy : ∀ i < 4, loader.legacyErrno + BitVec.ofNat 64 i ≠ a) :
    sendReturn loader env (patch s a b) = patch (sendReturn loader env s) a b := by
  unfold sendReturn
  split
  · rfl
  · rename_i e _
    have movePatch (m : Memory) (p : Address) (outside : ∀ i < 4, p + BitVec.ofNat 64 i ≠ a) :
        (m.write8 a b).write32 p e.toBitVec = (m.write32 p e.toBitVec).write8 a b := by
      rw [write32_bytes, write32_bytes]
      exact writeBytes_commute_patch _ _ _ _ _ (fun i fit => (outside i fit).symm)
    change (env.sendClobber.return (reply env.completion) s).setMem
      (failedErrno loader (s.mem.write8 a b) e.toBitVec) = _
    unfold failedErrno
    rw [movePatch _ _ legacy, movePatch _ _ tls]
    rfl

end Discv5.ShellSend.ARM64.MacOS
