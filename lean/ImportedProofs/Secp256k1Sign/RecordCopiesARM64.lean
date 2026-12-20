import ImportedProofs.Secp256k1Sign.RecordCopyLoanARM64
import ImportedProofs.Secp256k1Sign.RecordCopySpans

namespace Discv5.RecordBuild.ARM64
open Arm64
open Discv5.Baseline (Address Region)
open Discv5.Copy.ARM64

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {s : State}
    {state work : Address} {kind : Envelope} {x : Input} {sig bs : Bytes}

theorem CopyLoan.invoke {src dst : Region} {a b : Address} (loan : CopyLoan src dst s)
    (spans : CopySpans src dst a b bs.length)
    (fromAddr : source s = a) (toAddr : destination s = b) (len : size s = bs.length)
    (buf : Buffer s.mem a bs) :
    ∃ t events, Transfer s t bs events := by
  subst a b
  rw [← len] at spans
  obtain ⟨read,write,away⟩ := spans
  exact transfer (loan.entry read write away) len buf

theorem CopyLoan.body (loan : CopyLoan (scratchInput work) (scratchOutput work) s)
    (space : Space state work) (small : (payload x).length ≤ 233)
    (fromAddr : source s = work) (toAddr : destination s = kind.cursor work (payload x).length)
    (len : size s = (payload x).length) (sizeSig : kind = .record → sig.length = 64)
    (prior : Buffer s.mem work (payload x))
    (head : Buffer s.mem (kind.dest work) (kind.front (payload x).length sig)) :
    ∃ t events, Transfer s t (payload x) events ∧
      Envelope.BodyWritten kind state work x sig s.mem t.mem ∧
      destination t = kind.dest work + BitVec.ofNat 64 (kind.encoded x sig).length := by
  obtain ⟨t,events,done⟩ := loan.invoke (kind.copy_spans space small) fromAddr toAddr len prior
  have built := kind.write_body space small sizeSig prior head
  have effect := done.writes
  rw [toAddr] at effect
  refine ⟨t,events,done,effect.symm ▸ built,?_⟩
  rw [done.next,toAddr,built.next]

theorem CopyLoan.publish {initial : Arm64.Memory}
    (loan : CopyLoan ⟨work,2112⟩ ⟨state,2096⟩ s)
    (space : Space state work) (small : bs.length ≤ 300)
    (fromAddr : source s = work + 1808) (toAddr : destination s = state + 192)
    (len : size s = bs.length) (before : Buffer initial (work + 1808) bs)
    (store : s.mem = initial.write64 (state + 184) (BitVec.ofNat 64 bs.length)) :
    ∃ t events, Transfer s t bs events ∧
      t.mem = published initial state bs := by
  have buf := space.stage_length small before
  rw [← store] at buf
  obtain ⟨t,events,done⟩ := loan.invoke (space.publish_spans small) fromAddr toAddr len buf
  have effect := done.writes
  rw [toAddr,store] at effect
  exact ⟨t,events,done,effect⟩

end Discv5.RecordBuild.ARM64
