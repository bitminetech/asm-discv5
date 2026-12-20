import ImportedProofs.Secp256k1Sign.RecordCopyLoanX86_64
import ImportedProofs.Secp256k1Sign.RecordCopySpans

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address Region)
open Discv5.Copy.X86_64

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {s : Cpu} {g : Grants}
    {state work : Address} {kind : Envelope} {x : Input} {sig bs : Bytes}

theorem CopyLoan.invoke {src dst : Region} {a b : Address} (loan : CopyLoan g src dst s)
    (spans : CopySpans src dst a b bs.length)
    (fromAddr : s.regs.rsi = a) (toAddr : s.regs.rdi = b) (len : s.regs.rdx.toNat = bs.length)
    (buf : Buffer (byteView s.mem) a bs) :
    ∃ t events, Transfer g s t bs events := by
  subst a b
  rw [← len] at spans
  obtain ⟨read,write,away⟩ := spans
  exact transfer (loan.entry read write away) len buf

theorem CopyLoan.body (loan : CopyLoan g (scratchInput work) (scratchOutput work) s)
    (space : Space state work) (small : (payload x).length ≤ 233)
    (fromAddr : s.regs.rsi = work) (toAddr : s.regs.rdi = kind.cursor work (payload x).length)
    (len : s.regs.rdx.toNat = (payload x).length) (sizeSig : kind = .record → sig.length = 64)
    (prior : Buffer (byteView s.mem) work (payload x))
    (head : Buffer (byteView s.mem) (kind.dest work) (kind.front (payload x).length sig)) :
    ∃ t events, Transfer g s t (payload x) events ∧
      Envelope.BodyWritten kind state work x sig (byteView s.mem) (byteView t.mem) ∧
      t.regs.rax = kind.dest work + BitVec.ofNat 64 (kind.encoded x sig).length := by
  obtain ⟨t,events,done⟩ := loan.invoke (kind.copy_spans space small) fromAddr toAddr len prior
  have built := kind.write_body space small sizeSig prior head
  have effect := done.writes
  rw [toAddr] at effect
  refine ⟨t,events,done,effect.symm ▸ built,?_⟩
  rw [done.next,toAddr,built.next]

theorem CopyLoan.publish {initial : Arm64.Memory}
    (loan : CopyLoan g ⟨work,2112⟩ ⟨state,2096⟩ s)
    (space : Space state work) (small : bs.length ≤ 300)
    (fromAddr : s.regs.rsi = work + 1808) (toAddr : s.regs.rdi = state + 192)
    (len : s.regs.rdx.toNat = bs.length) (before : Buffer initial (work + 1808) bs)
    (store : (byteView s.mem) = initial.write64 (state + 184) (BitVec.ofNat 64 bs.length)) :
    ∃ t events, Transfer g s t bs events ∧
      (byteView t.mem) = published initial state bs := by
  have buf := space.stage_length small before
  rw [← store] at buf
  obtain ⟨t,events,done⟩ := loan.invoke (space.publish_spans small) fromAddr toAddr len buf
  have effect := done.writes
  rw [toAddr,store] at effect
  exact ⟨t,events,done,effect⟩

end Discv5.RecordBuild.X86_64
