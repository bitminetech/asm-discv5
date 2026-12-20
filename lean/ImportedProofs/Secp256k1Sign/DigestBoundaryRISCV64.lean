import ImportedProofs.Secp256k1Sign.HashCallRISCV64
import Proofs.Discv5IDVerifyRISCV64HashReturn

namespace Discv5.IDSign.RISCV64

set_option maxRecDepth 20000

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)
open Discv5.IDVerify.RISCV64 (sha_hash_return_frame)
open Discv5.Reseed.RISCV64 (physicalDigest physicalDigest_view)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (NativeEntry HashSchedule HashNativeRun HashReturn hashReference hashMessage wrapperStack wrapperFrame)

theorem hash_return_digest_octets {layout : TranslatedMemory} {initial out : CPU}
    {m : RegisterMachine} {input : Input}
    (view : VirtualState layout m out)
    (observed : ∀ i : Fin 32, layout.observed (initial.reg 12 + BitVec.ofNat 64 i.val))
    (digest : physicalDigest layout (initial.reg 12) m = input.digest.map UInt8.toBitVec) :
    octets out.mem (initial.reg 12) 32 = input.digest.toList := by
  have read := (physicalDigest_view view observed).symm.trans digest
  apply List.ext_getElem
  · simp [octets]
  · intro i _ within
    have fit : i < 32 := by simpa using within
    have byte := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) read
    simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at byte
    simp [octets]
    exact (congrArg UInt8.ofBitVec byte).trans (UInt8.ofBitVec_toBitVec _)

theorem hash_boundary {linked : Discv5.Hash.RISCV64.LinkedImage} {s : CPU} {input : Input}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {placement : Placement}
    {m : RegisterMachine}
    (entry : NativeEntry layout ordinary placement linked s m)
    (schedule : HashSchedule layout ordinary linked s)
    (sha : s.reg 13 = 0)
    (payload : (hashMessage s).bytes = input.preimage)
    (observed : ∀ i : Fin 32,
      layout.observed (s.reg 12 + BitVec.ofNat 64 i.val)) :
    let child := s
    ∃ final events out,
      HashNativeRun layout ordinary linked child schedule m events final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission child out ∧ HashReturn child out (hashReference child) ∧
      out.reg 3 = child.reg 3 ∧ out.reg 4 = child.reg 4 ∧
      octets out.mem (child.reg 12) 32 = input.digest.toList ∧
      (∀ a, ¬(wrapperStack child).Contains a →
        ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a →
        ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a →
        out.mem.read8 a = child.mem.read8 a) ∧
      Discv5.Reseed.RISCV64.KeepsEager child.mem out.mem := by
  obtain ⟨final, events, run, _, digest, _, _⟩ := hash_completed entry sha schedule
  obtain ⟨out, view, system, ram, permissions, returned, gp, tp, frame, eager⟩ := sha_hash_return_frame entry schedule run sha
  exact ⟨final, events, out, run, view, system, ram, permissions, returned, gp, tp,
    hash_return_digest_octets view observed (hash_matches_preimage digest sha payload), frame, eager⟩


end Discv5.IDSign.RISCV64
