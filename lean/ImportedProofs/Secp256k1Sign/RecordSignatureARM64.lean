import ImportedProofs.Secp256k1Sign.RecordSignature
import ImportedProofs.Secp256k1Sign.RecordPublishArgsARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Discv5.Baseline (Address Region)
open Discv5.RLPBytes.ARM64 (Entry input output code ImageLoaded continuation dst src length dataBytes result)

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

structure SignatureWindow (state work : Address) (s : State) : Prop extends Space state work where
  live : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  image : ImageLoaded s.pc s.mem
  imageExtent : (code s).Valid
  separate : (code s).Disjoint ⟨work,2112⟩
  readable : ∀ q, (⟨work,2112⟩ : Region).Contains q → s.mem.canRead q 1 = true
  writable : ∀ q, (⟨work,2112⟩ : Region).Contains q → s.mem.canWrite q 1 = true
  linkAligned : (continuation s).toNat % 4 = 0
  linkOutside : ¬(code s).Contains (continuation s)
  executable : s.mem.canExec (continuation s) 4 = true

structure SignaturePosition (work : Address) (x : Input) (sig : ByteArray) (s : State) : Prop where
  ready : SigInput work x sig s.mem
  ptr : src s = work + 1712
  size : length s = 64#64
  cursor : dst s = sigStart work x

variable {state work : Address} {x : Input} {sig : ByteArray} {s : State}

theorem SignaturePosition.bytes (pos : SignaturePosition work x sig s) :
    dataBytes s = sig.data.toList.map UInt8.toBitVec := by
  rw [dataBytes,pos.ptr,pos.size,show (64#64).toNat = 64 from rfl,octets_read,pos.ready.raw]

theorem SignaturePosition.entry (pos : SignaturePosition work x sig s)
    (loan : SignatureWindow state work s) : Entry s := by
  obtain ⟨read,write,endOK,apart⟩ := sig_geometry loan.toSpace pos.ready.fits
  have source : input s = ⟨work + 1712,64⟩ := by rw [input,pos.ptr,pos.size];rfl
  have dest : output s = ⟨sigStart work x,66⟩ := by
    change (⟨dst s,(result s).length⟩ : Region) = _
    rw [pos.cursor,result,pos.bytes]
    exact congrArg (fun n => (⟨sigStart work x,n⟩ : Region)) pos.ready.size
  refine ⟨loan.live,loan.image,?_,?_,?_,loan.imageExtent,?_,?_,?_,?_,loan.stack,
    loan.linkAligned,loan.linkOutside,loan.executable⟩
  · rw [source]; exact read.valid
  · rw [dest]; exact write.valid
  · rw [dest]; exact endOK
  · rw [dest]; exact fun q hit inside => loan.separate q hit (write.contained q inside)
  · rw [source,dest]; exact apart
  · rw [source]
    intro j fit
    exact loan.readable _ (read.contained _ (offset_in read.valid fit))
  · rw [dest]
    intro j fit
    exact loan.writable _ (write.contained _ (offset_in write.valid fit))

theorem SignaturePosition.run (pos : SignaturePosition work x sig s)
    (loan : SignatureWindow state work s) :
    ∃ t trace, EncodedField sig.data.toList s t trace ∧ SigWritten state work x sig s.mem t.mem ∧
      t.readReg64 .x0 = Envelope.record.cursor work (payload x).length := by
  have fit : sig.data.toList.length < 2^64 := by
    have len : sig.data.size = 64 := pos.ready.length
    rw [Array.length_toList,len];decide
  obtain ⟨t,trace,done⟩ := encode_field (pos.entry loan) (pos.bytes) fit
  have built := pos.ready.encoded loan.toSpace
  have ptr : (output s).base = sigStart work x := pos.cursor
  refine ⟨t,trace,done,?_,?_⟩
  · rw [done.memory,ptr]
    exact built
  rw [done.cursor,ptr,built.next]

end Discv5.RecordBuild.ARM64
