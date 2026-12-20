import ImportedProofs.Secp256k1Sign.RecordSeal
import ImportedProofs.Secp256k1Sign.RecordSignatureARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address Region)
set_option maxHeartbeats 2500000
set_option maxRecDepth 36000

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Discv5.RLPBytes.ARM64

variable {state work base : Address} {s u t v : State} {x : Input} {sig sig' : ByteArray}
  {l : LinkLayout} {events events' : List Access}

theorem signature_position (pc : s.pc = base + 0xdc) (l : LinkLayout)
    (ready : SigInput s.sp x sig s.mem) (cursor : s.readReg64 .x0 = sigStart s.sp x) :
    SignaturePosition s.sp x sig (runDecoded (signatureArgs ++ [branch l .signature]) s) := by
  obtain ⟨_,_,_,mem,_,_,_,dst,src,size⟩ := signature_args l pc
  refine ⟨?_,src,size,dst.trans cursor⟩
  rw [mem]
  exact ready

structure Seal (state work : Address) (x : Input) (sig : ByteArray)
    (s t : State) (events : List Access) : Prop where
  pos : SignaturePosition work x sig s
  entry : Entry s
  done : EncodedField sig.data.toList s t events
  written : SigWritten state work x sig s.mem t.mem
  next : t.readReg64 .x0 = Envelope.record.cursor work (payload x).length
  stateReg : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20

theorem seal_run (pos : SignaturePosition work x sig s) (loan : SignatureWindow state work s) :
    ∃ t events, Seal state work x sig s t events := by
  obtain ⟨t,trace,done,written,next⟩ := pos.run loan
  have regs := done.restored.2.2.2.registers
  exact ⟨t,trace,pos,pos.entry loan,done,written,next,regs 19#5 (by decide),regs 20#5 (by decide)⟩

theorem Seal.public (one : Seal state work x sig s t events)
    (two : Seal state work x sig' u v events') (pc : s.pc = u.pc) :
    events.map byteAccess = events'.map byteAccess :=
  signature_access one.entry two.entry one.done.run two.done.run pc
    (one.pos.cursor.trans two.pos.cursor.symm) (one.pos.ptr.trans two.pos.ptr.symm) one.pos.size two.pos.size

end Discv5.RecordBuild.ARM64
