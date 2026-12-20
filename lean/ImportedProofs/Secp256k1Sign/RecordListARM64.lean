import ImportedProofs.Secp256k1Sign.RecordEnvelope
import ImportedProofs.Secp256k1Sign.RecordWriteARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address Region)
open Arm64
open Discv5.RLPHeader.ARM64

set_option maxRecDepth 28000
set_option maxHeartbeats 1800000

structure HeaderWindow (state work : Address) (s : State) : Prop extends Space state work where
  live : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  image : ImageLoaded s.pc s.mem
  imageExtent : (code s).Valid
  separate : (code s).Disjoint ⟨work,2112⟩
  writable : ∀ q, (⟨work,2112⟩ : Region).Contains q → s.mem.canWrite q 1 = true
  linkAligned : (continuation s).toNat % 4 = 0
  linkOutside : ¬(code s).Contains (continuation s)
  executable : s.mem.canExec (continuation s) 4 = true

structure HeaderPosition (kind : Envelope) (work : Address) (x : Input) (s : State) : Prop where
  early : (payload x).length ≤ 233
  dest : s.readReg64 .x0 = kind.dest work
  size : length s = BitVec.ofNat 64 (kind.amount (payload x).length)
  listTag : tag s = 0xc0#64

variable {state work : Address} {x : Input} {kind : Envelope} {s t : State}

theorem HeaderPosition.extent (pos : HeaderPosition kind work x s) :
    output s = kind.span work (payload x).length := by
  rw [output,result,pos.dest,pos.size,pos.listTag]
  rfl

theorem HeaderPosition.entry (pos : HeaderPosition kind work x s)
    (loan : HeaderWindow state work s) : Entry s := by
  obtain ⟨dest,room⟩ := kind.region loan.toSpace pos.early
  refine ⟨loan.live,loan.image,.inr pos.listTag,?_,?_,loan.imageExtent,?_,?_,loan.stack,
    loan.linkAligned,loan.linkOutside,loan.executable⟩
  · rw [pos.extent]; exact dest.valid
  · rw [pos.extent]; exact room
  · rw [pos.extent]; exact fun q hit inside => loan.separate q hit (dest.contained q inside)
  · rw [pos.extent]
    intro j fit
    exact loan.writable _ (dest.contained _ (offset_in dest.valid fit))

theorem HeaderPosition.run (pos : HeaderPosition kind work x s)
    (loan : HeaderWindow state work s)
    (prior : Buffer s.mem work (payload x)) :
    ∃ t trace, EncodedHeader (BitVec.ofNat 64 (kind.amount (payload x).length)) s t trace ∧
      Envelope.Written kind state work x s.mem t.mem ∧
      t.readReg64 .x0 = kind.dest work + BitVec.ofNat 64 (kind.bytes (payload x).length).length := by
  obtain ⟨t,trace,done⟩ := encode_header (pos.entry loan) pos.size pos.listTag
  have ptr : (output s).base = kind.dest work := pos.dest
  refine ⟨t,trace,done,?_,?_⟩
  · rw [done.memory,ptr]
    exact kind.written loan.toSpace pos.early prior
  · rw [done.cursor,ptr];rfl

end Discv5.RecordBuild.ARM64
