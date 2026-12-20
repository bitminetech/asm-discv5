import ImportedProofs.Secp256k1Sign.RecordSignerExitARM64
import ImportedProofs.Secp256k1Sign.RecordContentTraceARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000

structure BeforeAssets (l : LinkLayout) (s : State) : Prop where
  running : s.status = .Running
  save : SaveAccess s
  restore : RestoreGrant s
  apart : ∀ i < 2096, 96 ≤ (statePtr s + BitVec.ofNat 64 i - (s.sp - 96)).toNat
  stateRead : ∀ q, (⟨statePtr s,2096⟩ : Region).Contains q → s.mem.canRead q 1 = true
  sequenceCode : ResidentCall (workPtr s) (target l s.pc .sequence) (s.pc + 0x30) 21
    (fun j => RLPUInt.ARM64.words[j]!) s.mem
  fieldCode : ∀ part, ResidentCall (workPtr s) (target l s.pc .key) (resume s.pc part) 32
    (fun j => RLPBytes.ARM64.words[j]!) s.mem
  header : HeaderAsset l s.pc (workPtr s) .content s.mem
  body : BodyAsset l s.pc (workPtr s) .content s.mem

variable {l : LinkLayout} {s : State} {x : Input} {sk : Vector UInt8 32} {addr : Address}

theorem BeforeAssets.separate (a : BeforeAssets l s) (q : Address) (saved : savedAt s q) :
    ¬Copy.ARM64.Within (statePtr s + 184) 308 q := by
  obtain ⟨i,hi,eq⟩ := saved
  rintro ⟨j,hj,atState⟩
  have h := a.apart (184+j) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
  change 96 ≤ (statePtr s + 184 + BitVec.ofNat 64 j - (s.sp - 96)).toNat at h
  rw [← atState,eq,show s.sp - 96 + BitVec.ofNat 64 i - (s.sp - 96) = BitVec.ofNat 64 i by bv_omega,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem BeforeAssets.seed (a : BeforeAssets l s) (started : Started l x sk s)
    (room : SignSpace (statePtr s) (workPtr s) 2032) (buffer : BufferAccess (workPtr s) s.mem) :
    SeedGrant l s.pc (statePtr s) (workPtr s) (sequenceCall l s) := by
  have touched := started.storage
  have sequence := a.sequenceCode.updated touched
  have fields part := (a.fieldCode part).updated touched
  have loop : LoopGrant l s.pc (statePtr s) (workPtr s) (sequenceCall l s).mem :=
    ⟨room.toSpace,room.aligned,fun q hit => touched.readable q 1 (a.stateRead q hit),
      (buffer.updated touched).write,(fields .key).image,(fields .key).valid,(fields .key).separate,
      fun part => ⟨(fields part).aligned,(fields part).outside,(fields part).resume⟩⟩
  refine ⟨loop,started.loaded.live.trans a.running,?_,?_,?_,?_,?_,?_⟩
  · rw [started.reached.pc];exact sequence.image
  · rw [RLPUInt.ARM64.code,started.reached.pc];exact sequence.valid
  · rw [RLPUInt.ARM64.code,started.reached.pc];exact sequence.separate
  · rw [started.reached.back];exact sequence.aligned
  · rw [RLPUInt.ARM64.code,started.reached.pc,started.reached.back];exact sequence.outside
  · rw [started.reached.back];exact sequence.resume

theorem BeforeAssets.payload (a : BeforeAssets l s) (data : StateInput s.mem (statePtr s) x sk)
    (room : SignSpace (statePtr s) (workPtr s) 2032)
    (grant : SignGrant (statePtr s) (workPtr s) addr s) :
    ∃ out trace history, PayloadRun l x sk s out trace history := by
  have span (k : Nat) (hk : k + 8 ≤ 2096) :
      (frameMem s 96).canRead (statePtr s + BitVec.ofNat 64 k) 8 = true := by
    apply writeWords_canRead _ _ _ 12
    apply caller_read_of_bytes
    intro j hj
    apply a.stateRead
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_in room.stateValid (by omega)
  have opened := start_record l data a.save (span 104 (by decide)) a.apart
  exact opened.run_payload (a.seed opened room grant.buffer_access) (span 496 (by decide))

end Discv5.RecordBuild.ARM64
