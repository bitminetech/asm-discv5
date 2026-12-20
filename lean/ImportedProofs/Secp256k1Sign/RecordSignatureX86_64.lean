import ImportedProofs.Secp256k1Sign.RecordSignature
import ImportedProofs.Secp256k1Sign.RecordCommitX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address Region)
open Discv5.RLPBytes.X86_64

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

structure SignatureWindow (a : Authority) (state work : Address) (s : Cpu) : Prop extends Space state work where
  live : s.ms = none
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  stackExtent : (returnSlot s).Valid
  codeSeparate : (code s).Disjoint ⟨work,2112⟩
  stackSeparate : (returnSlot s).Disjoint ⟨work,2112⟩
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  codeCanonical : ∀ off < 109, canonical (s.rip + BitVec.ofNat 64 off) = true
  returnTarget : canonical (continuation s) = true
  codeExecutable : ∀ addr, (code s).Contains addr → a.executable addr
  writable : ∀ q, (⟨work,2112⟩ : Region).Contains q → a.writable q
  readable : ∀ q, (⟨work,2112⟩ : Region).Contains q → a.readable q
  stackReadable : ∀ addr, (returnSlot s).Contains addr → a.readable addr
  returnOutside : ¬ (code s).Contains (continuation s)
  returnExecutable : a.executable (continuation s)

structure SignaturePosition (work : Address) (x : Input) (sig : ByteArray) (s : Cpu) : Prop where
  ready : SigInput work x sig (byteView s.mem)
  ptr : src s = work + 1712
  size : length s = 64#64
  cursor : dst s = sigStart work x

variable {state work : Address} {x : Input} {sig : ByteArray} {a : Authority} {s : Cpu}

theorem SignaturePosition.bytes (pos : SignaturePosition work x sig s) :
    dataBytes s = sig.data.toList.map UInt8.toBitVec := by
  rw [dataBytes,pos.ptr,pos.size,show (64#64).toNat = 64 from rfl,octets_read,pos.ready.raw]

theorem SignaturePosition.entry (pos : SignaturePosition work x sig s)
    (loan : SignatureWindow a state work s) : Entry a s := by
  obtain ⟨read,write,endOK,apart⟩ := sig_geometry loan.toSpace pos.ready.fits
  have source : input s = ⟨work + 1712,64⟩ := by rw [input,pos.ptr,pos.size];rfl
  have dest : output s = ⟨sigStart work x,66⟩ := by
    change (⟨dst s,(result s).length⟩ : Region) = _
    rw [pos.cursor,result,pos.bytes]
    exact congrArg (fun n => (⟨sigStart work x,n⟩ : Region)) pos.ready.size
  refine ⟨loan.live,loan.loaded,loan.codeExtent,?_,?_,?_,loan.stackExtent,?_,?_,?_,
    loan.stackAligned,loan.directionClear,loan.returnStackCanonical,loan.codeCanonical,
    loan.returnTarget,loan.codeExecutable,?_,?_,loan.stackReadable,loan.returnOutside,loan.returnExecutable⟩
  · rw [source]; exact read.valid
  · rw [dest]; exact write.valid
  · rw [dest]; exact endOK
  · rw [dest]; exact fun q hit inside => loan.codeSeparate q hit (write.contained q inside)
  · rw [source,dest]; exact apart
  · rw [dest]; exact fun q hit inside => loan.stackSeparate q hit (write.contained q inside)
  · rw [dest]; exact fun q inside => loan.writable q (write.contained q inside)
  · rw [source]; exact fun q inside => loan.readable q (read.contained q inside)

theorem SignaturePosition.run (pos : SignaturePosition work x sig s)
    (loan : SignatureWindow a state work s) :
    ∃ t trace, EncodedField a sig.data.toList s t trace ∧ SigWritten state work x sig (byteView s.mem) (byteView t.mem) ∧
      t.regs.rax = Envelope.record.cursor work (payload x).length := by
  have fit : sig.data.toList.length < 2^64 := by
    have len : sig.data.size = 64 := pos.ready.length
    rw [Array.length_toList,len];decide
  obtain ⟨t,trace,done⟩ := encode_field (pos.entry loan) (pos.bytes) fit
  have built := pos.ready.encoded loan.toSpace
  have ptr : (output s).base = sigStart work x := pos.cursor
  refine ⟨t,trace,done,?_,?_⟩
  · rw [done.memory,ptr,write_projection]
    exact built
  rw [done.cursor,ptr,built.next]

end Discv5.RecordBuild.X86_64
