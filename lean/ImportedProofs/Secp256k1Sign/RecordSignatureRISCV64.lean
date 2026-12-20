import ImportedProofs.Secp256k1Sign.RecordSignature
import ImportedProofs.Secp256k1Sign.RecordPublishArgsRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address Region)
open Discv5.Copy.RISCV64 (Placement codeView)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.RLPBytes.RISCV64

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

structure SignatureWindow (layout : TranslatedMemory) (p : Placement) (base state work : Address)
    (s : Machine) : Prop extends Space state work where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : (textRegion base).Valid
  loaded : CodeLoaded p base s
  mapping : ∀ q, p.physical q = layout.backing q
  observed : ∀ q, (⟨work,2112⟩ : Region).Contains q → layout.observed q
  exclusive : Exclusive layout work 2112
  ptr : s.regs.get? .x10 = some (pointer s)
  data : s.regs.get? .x11 = some (source s)
  size : s.regs.get? .x12 = some (inputValue s)
  stack : ∃ sp, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬(textRegion base).Contains (link s)
  executable : p.executable (link s)
  platform : LinuxBoundary p s (textRegion base) (input s) (output p s)

structure SignaturePosition (work : Address) (x : Input) (sig : ByteArray) (s : Machine) (m : Arm64.Memory) : Prop where
  ready : SigInput work x sig m
  ptr : source s = work + 1712
  size : inputValue s = 64#64
  cursor : pointer s = sigStart work x

variable {state work : Address} {x : Input} {sig : ByteArray} {s : Machine} {layout : TranslatedMemory}
    {p : Placement} {base : Address} {m : Arm64.Memory}

theorem SignaturePosition.bytes (pos : SignaturePosition work x sig s m)
    (loan : SignatureWindow layout p base state work s) (ram : layout.Agrees s m) :
    dataBytes p s = sig.data.toList.map UInt8.toBitVec := by
  rw [dataBytes,pos.ptr,pos.size,show (64#64).toNat = 64 from rfl,octets_read p s m _ _,pos.ready.raw]
  intro j fit
  let addr := work + 1712 + BitVec.ofNat 64 j
  have read := (sig_geometry loan.toSpace pos.ready.fits).1
  have inside := loan.observed addr (read.contained _ (offset_in read.valid fit))
  change (s.mem[(p.physical addr).toNat]?).getD 0 = _
  rw [loan.mapping]
  exact ram _ inside

theorem SignaturePosition.entry (pos : SignaturePosition work x sig s m)
    (loan : SignatureWindow layout p base state work s) (ram : layout.Agrees s m) : Entry p s base := by
  obtain ⟨read,write,endOK,apart⟩ := sig_geometry loan.toSpace pos.ready.fits
  have source : input s = ⟨work + 1712,64⟩ := by rw [input,pos.ptr,pos.size];rfl
  have dest : output p s = ⟨sigStart work x,66⟩ := by
    change (⟨pointer s,(result p s).length⟩ : Region) = _
    rw [pos.cursor,result,pos.bytes loan ram]
    exact congrArg (fun n => (⟨sigStart work x,n⟩ : Region)) pos.ready.size
  refine ⟨loan.pc,loan.aligned,loan.extent,?_,?_,?_,loan.loaded,loan.ptr,loan.data,loan.size,
    loan.stack,loan.linkReg,loan.linkAligned,loan.linkOutside,loan.executable,loan.platform⟩
  · rw [source];exact read.valid
  · rw [dest];exact write.valid
  · rw [dest];exact endOK

theorem SignaturePosition.run (pos : SignaturePosition work x sig s m)
    (loan : SignatureWindow layout p base state work s) (ram : layout.Agrees s m) :
    ∃ t trace u, EncodedField p base sig.data.toList s t trace ∧ layout.Agrees t u ∧
      u = m.writeBytes (sigStart work x) (field sig.data.toList) ∧
      SigWritten state work x sig m u ∧
      t.regs.get? .x10 = some (Envelope.record.cursor work (payload x).length) := by
  have fit : sig.data.toList.length < 2^64 := by
    have len : sig.data.size = 64 := pos.ready.length
    rw [Array.length_toList,len];decide
  obtain ⟨t,trace,done⟩ := encode_field (pos.entry loan ram) (pos.bytes loan ram) fit
  have built := pos.ready.encoded loan.toSpace
  have exclusive : Exclusive layout (sigStart work x) (field sig.data.toList).length := by
    intro j hj q seen
    rw [sig_start,BitVec.add_assoc,← BitVec.ofNat_add]
    have bound := (Envelope.record.bounds pos.ready.fits).2.2.1
    rw [pos.ready.size] at hj
    exact loan.exclusive _ (by unfold sigOff;omega) q seen
  refine ⟨t,trace,_,done,?_,rfl,built,?_⟩
  · intro q h
    rw [done.memory,pos.cursor]
    exact copy_projection _ ram loan.mapping exclusive q h
  rw [done.cursor,pos.cursor,built.next]

end Discv5.RecordBuild.RISCV64
