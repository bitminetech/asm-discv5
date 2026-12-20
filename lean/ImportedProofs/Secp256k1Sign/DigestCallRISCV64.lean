import ImportedProofs.Secp256k1Sign.DigestBoundaryRISCV64
import Proofs.Discv5IDVerifyRISCV64HashPermissions

namespace Discv5.IDSign.RISCV64

open Discv5.IDVerify.RISCV64 (hashLayout hashCallView hashCallView_message hashReturnView
  hashReturnView_octet hashReturnView_lift hashReturnView_permissions hashReturnView_abi
  hashCallMemory_octet hashReturnView_eager hashCallMemory_eager)
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission KeepsEager)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (NativeEntry HashSchedule HashNativeRun HashReturn hashReference hashMessage wrapperStack wrapperFrame)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem hash_boundary_scoped {linked : Discv5.Hash.RISCV64.LinkedImage} {child : CPU} {input : Input}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {placement : Placement} {m : RegisterMachine}
    (entry : NativeEntry (hashLayout layout child) ordinary placement linked (hashCallView layout child child) m)
    (schedule : HashSchedule (hashLayout layout child) ordinary linked (hashCallView layout child child))
    (sha : child.reg 13 = 0)
    (payload : (hashMessage child).bytes = input.preimage)
    (observed : ∀ i : Fin 32, layout.observed (child.reg 12 + BitVec.ofNat 64 i.val)) :
    ∃ final events out,
      HashNativeRun (hashLayout layout child) ordinary linked (hashCallView layout child child) schedule m events final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission child out ∧ HashReturn child out (hashReference child) ∧
      out.reg 3 = child.reg 3 ∧ out.reg 4 = child.reg 4 ∧
      octets out.mem (child.reg 12) 32 = input.digest.toList ∧
      (∀ a, ¬(wrapperStack child).Contains a →
        ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a →
        ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a → out.mem.read8 a = child.mem.read8 a) ∧
      KeepsEager child.mem out.mem := by
  have maskedSHA : (hashCallView layout child child).reg 13 = 0 := sha
  have maskedPayload : (hashMessage (hashCallView layout child child)).bytes = input.preimage := by
    rw [hashCallView_message]
    exact payload
  obtain ⟨final, events, out, run, view, system, ram, perms, abi, gp, tp, digest, frame, eager⟩ :=
    hash_boundary entry schedule maskedSHA maskedPayload observed
  have bytes : (hashReturnView child out).mem.read8 = out.mem.read8 := funext (hashReturnView_octet child out)
  refine ⟨final, events, hashReturnView child out, run, hashReturnView_lift view, system, ram,
    hashReturnView_permissions perms, hashReturnView_abi abi, gp, tp, ?_, ?_, ?_⟩
  · simpa only [octets, bytes] using digest
  · intro a outWrapper outSHA outDigest
    exact (hashReturnView_octet child out a).trans
      ((frame a outWrapper outSHA outDigest).trans (hashCallMemory_octet layout child child.mem a))
  · intro a initialEager
    rw [hashReturnView_eager]
    exact eager a ((hashCallMemory_eager ..).trans initialEager)

end Discv5.IDSign.RISCV64
