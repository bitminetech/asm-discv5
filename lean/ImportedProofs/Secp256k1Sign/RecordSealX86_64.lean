import ImportedProofs.Secp256k1Sign.RecordSeal
import ImportedProofs.Secp256k1Sign.RecordSignatureX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address Region)
set_option maxHeartbeats 2500000
set_option maxRecDepth 36000

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RLPBytes.X86_64

variable {state work base : Address} {s u t v : Cpu} {x : Input} {sig sig' : ByteArray}
  {l : LinkLayout} {events events' : List Access} {a b : Authority}

theorem signature_position (live : s.ms = none) (l : LinkLayout) (base : Address)
    (ready : SigInput s.regs.rsp x sig (byteView s.mem)) (cursor : s.regs.rax = sigStart s.regs.rsp x)
    (room : ReturnSpace state s.regs.rsp s.regs.rsp) :
    let t := enter .signature l base (execute signatureArgs s)
    SignaturePosition s.regs.rsp x sig t ∧ continuation t = base + 268 ∧
    t.regs.rsp = s.regs.rsp - 8#64 ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ StateKept (byteView s.mem) (byteView t.mem) state := by
  obtain ⟨_,_,mem,sp,rbx,rbp,r12,_,dst,src,size⟩ := signature_args live
  let u := execute signatureArgs s
  let t := enter .signature l base u
  have same (p : Address) (away : ∀ j < 8, p ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
      (byteView t.mem).cells p = (byteView s.mem).cells p := by
    change (byteView (u.mem.writeSize .q (u.regs.rsp - 8#64) _)).cells p = _
    unfold u
    rw [mem,sp]
    simp only [byteView,Arm64.Memory.ofFn,push_preserves away]
  refine ⟨⟨ready.keep (fun i hi => same _ (room.offWork i hi)),src,size,dst.trans cursor⟩,?_,?_,
    rbx,rbp,r12,fun i hi => same _ (room.offState i hi)⟩
  · change (u.mem.writeSize .q (u.regs.rsp - 8#64) _).readSize .q (u.regs.rsp - 8#64) = _
    rw [Crypto.X86_64.read64_write64];rfl
  · exact congrArg (fun r => r - 8#64) sp

structure Seal (a : Authority) (state work : Address) (x : Input) (sig : ByteArray)
    (s t : Cpu) (events : List Access) : Prop where
  pos : SignaturePosition work x sig s
  entry : Entry a s
  done : EncodedField a sig.data.toList s t events
  written : SigWritten state work x sig (byteView s.mem) (byteView t.mem)
  next : t.regs.rax = Envelope.record.cursor work (payload x).length
  stateReg : t.regs.rbx = s.regs.rbx
  count : t.regs.rbp = s.regs.rbp
  record : t.regs.r12 = s.regs.r12

theorem seal_run (pos : SignaturePosition work x sig s) (loan : SignatureWindow a state work s) :
    ∃ t events, Seal a state work x sig s t events := by
  obtain ⟨t,trace,done,written,next⟩ := pos.run loan
  have regs := done.restored.2.2.2.symm
  exact ⟨t,trace,pos,pos.entry loan,done,written,next,(show (protectedState t).regs.rbx = (protectedState s).regs.rbx from
      congrArg (fun c : Cpu => c.regs.rbx) regs),
    (show (protectedState t).regs.rbp = (protectedState s).regs.rbp from
      congrArg (fun c : Cpu => c.regs.rbp) regs),(show (protectedState t).regs.r12 = (protectedState s).regs.r12 from
      congrArg (fun c : Cpu => c.regs.r12) regs)⟩

theorem Seal.public (one : Seal a state work x sig s t events)
    (two : Seal b state work x sig' u v events') (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) :
    events.map byteAccess = events'.map byteAccess :=
  signature_access one.entry two.entry one.done.run two.done.run pc sp
    (one.pos.cursor.trans two.pos.cursor.symm) (one.pos.ptr.trans two.pos.ptr.symm) one.pos.size two.pos.size

end Discv5.RecordBuild.X86_64
