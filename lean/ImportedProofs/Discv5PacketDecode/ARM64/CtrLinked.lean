import ImportedProofs.Discv5PacketDecode.ARM64.MaskCall
import ImportedProofs.Discv5PacketDecode.ARM64.Native
import Proofs.AES128CTR.ARM64Scheduling

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.AES128CTR.ARM64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

theorem ctr_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {events : List InstructionObservation} (run : CtrNativeRun ctr s events t) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step s t op routine rest form live site fetched _ ih =>
    have admitted : Operation op := by
      cases form with
      | localStep good => exact .localStep good
      | call delta => exact .call delta
    exact @LinkedExecution.step Routine (imageAt base copy ctr loadBE calls) s t op (.ctr routine) rest
      admitted live site fetched ih

theorem MaskEntry.linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteArray} {nodeId : NodeId} {iv : Block} {permissions : BorrowScope}
    (entry : MaskEntry ctr s packet nodeId iv) (granted : ScopedPermissions permissions s.mem) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (executeCtrSuccess s) ∧
      NativeReturn s (executeCtrSuccess s) ∧
      (∀ e ∈ events, CallAccess permissions (observedAccessEvent e)) ∧
      events = wrapperSuccessEvents s ∧ events.length ≤ wrapperSuccessBudget ((maskInputList packet).bytes.size) ∧
      (executeCtrSuccess s).readReg64 .x0 = 0#64 ∧
      EncodedByteList (executeCtrSuccess s).mem (s.readReg64 .x3) (maskOutputList packet nodeId iv) ∧
      (∀ p, ¬(wrapperStackRegion s).Contains p → ¬(wrapperWritten s).Contains p →
        (executeCtrSuccess s).mem.cells p = s.mem.cells p) := by
  obtain ⟨events, child, trace, bound, status, encoding, frame⟩ := entry.execute granted
  exact ⟨events, ctr_linked child.run, child.returns, child.run.borrowed_accesses granted,
    trace, bound, status, encoding, frame⟩

end Discv5.PacketDecode.ARM64
