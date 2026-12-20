import ImportedProofs.Secp256k1Sign.RecordMeasureARM64

namespace Discv5.RecordBuild.ARM64
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000
open Discv5.Baseline (Address)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

def statePtr (s : State) := s.readReg64 .x0
def workPtr (s : State) := s.sp - 2208

variable {l : LinkLayout} {s : State} {x : Input} {sk : Vector UInt8 32}

structure Started (l : LinkLayout) (x : Input) (sk : Vector UInt8 32) (s : State) : Prop where
  loaded : Opened s (runDecoded prepare s)
  edge : runDecoded (prepare ++ [branch l .sequence]) s = sequenceCall l s
  reached : AtSequence l s (sequenceCall l s)
  kept : StateKept s.mem (sequenceCall l s).mem (statePtr s)
  table : StateInput (sequenceCall l s).mem (statePtr s) x sk
  ptr : (sequenceCall l s).readReg64 .x19 = statePtr s
  seq : RLPUInt.ARM64.length (sequenceCall l s) = x.seq.toBitVec

theorem start_record (l : LinkLayout) (data : StateInput s.mem (statePtr s) x sk)
    (access : SaveAccess s) (read : (frameMem s 96).canRead (statePtr s + 104) 8 = true)
    (apart : ∀ i < 2096, 96 ≤ (statePtr s + BitVec.ofNat 64 i - (s.sp - 96)).toNat) :
    Started l x sk s := by
  have loaded := open_frame s access read
  have reached := at_sequence l loaded (fun j => by
    have h := apart (104+j.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    exact h)
  have kept : StateKept s.mem (sequenceCall l s).mem (statePtr s) := by
    rw [reached.memory]
    exact fun i hi => writeWords_outside _ _ _ 12 _ (apart i hi)
  refine ⟨loaded,?_,reached,kept,data.keep kept,?_,reached.seq.trans data.sequence⟩
  · rw [Crypto.Poly1305.ARM64.run_append,sequenceCall,call_effect l .sequence s.pc _ loaded.pc]
  · exact loaded.state

theorem Started.payload (a : Started l x sk s)
    (g : SeedGrant l s.pc (statePtr s) (workPtr s) (sequenceCall l s))
    (read : (frameMem s 96).canRead (statePtr s + 496) 8 = true) :
    ∃ t events history u, EncodedSequence x (sequenceCall l s) t events ∧
      Rounds l s.pc (statePtr s) (workPtr s) x sk (beginLoop t) x.entries.length history u ∧
      LoopHead s.pc (statePtr s) (workPtr s) x sk x.entries.length (payload x) u ∧
      LocalWrite (workPtr s) false (sequenceCall l s).mem (runDecoded payloadGuard u).mem ∧
      Measured s.pc (statePtr s) (workPtr s) x sk s (runDecoded payloadGuard u) := by
  obtain ⟨t,events,history,u,done,rounds,last,touched,result⟩ := encode_payload g a.table a.ptr
    a.reached.dst a.reached.stack a.seq a.reached.back (by rw [a.reached.memory];exact read)
  refine ⟨t,events,history,u,done,rounds,last,touched,a.kept.trans result.kept,result.ptr,result.stack,
    result.live,result.size,result.prior,?_,result.proceed⟩
  intro large
  obtain ⟨pc,rc,frame⟩ := result.decline large
  exact ⟨pc,rc,frame.surround a.kept (fun _ _ => rfl)⟩

end Discv5.RecordBuild.ARM64
