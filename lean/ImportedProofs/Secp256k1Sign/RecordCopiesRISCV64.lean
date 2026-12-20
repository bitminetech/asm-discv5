import ImportedProofs.Secp256k1Sign.RecordCopyLoanRISCV64
import ImportedProofs.Secp256k1Sign.RecordCopySpans

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Baseline (Address Region)
open Discv5.Copy.RISCV64

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {layout : TranslatedMemory} {s : RegisterMachine} {p : Placement} {base : Address} {m : Arm64.Memory}
    {state work : Address} {kind : Envelope} {x : Input} {sig bs : Bytes}

theorem CopyLoan.invoke {src dst : Region} {a b : Address} (loan : CopyLoan layout p base src dst s)
    (view : layout.Agrees s m) (plan : Policy layout p) (tick : Nat)
    (spans : CopySpans src dst a b bs.length)
    (fromAddr : sourcePointer s = a) (toAddr : pointer s = b) (len : (output s).size = bs.length)
    (buf : Buffer m a bs) :
    ∃ t events, Transfer layout p base s t m bs events plan tick := by
  subst a b
  rw [← len] at spans
  obtain ⟨read,write,away⟩ := spans
  exact loan.run read write away view len buf plan tick

theorem CopyLoan.body (loan : CopyLoan layout p base (scratchInput work) (scratchOutput work) s)
    (view : layout.Agrees s m) (plan : Policy layout p) (tick : Nat)
    (space : Space state work) (small : (payload x).length ≤ 233)
    (fromAddr : sourcePointer s = work) (toAddr : pointer s = kind.cursor work (payload x).length)
    (len : (output s).size = (payload x).length) (sizeSig : kind = .record → sig.length = 64)
    (prior : Buffer m work (payload x))
    (head : Buffer m (kind.dest work) (kind.front (payload x).length sig)) :
    ∃ t events u, Transfer layout p base s t m (payload x) events plan tick ∧
      layout.Agrees t u ∧
      Envelope.BodyWritten kind state work x sig m u ∧
      t.regs.get? .x10 = some (kind.dest work + BitVec.ofNat 64 (kind.encoded x sig).length) := by
  obtain ⟨t,events,done⟩ := loan.invoke view plan tick (kind.copy_spans space small) fromAddr toAddr len prior
  have built := kind.write_body space small sizeSig prior head
  have effect := done.writes
  rw [toAddr] at effect
  refine ⟨t,events,_,done,effect,built,?_⟩
  rw [done.next,toAddr,built.next]

theorem CopyLoan.publish {initial : Arm64.Memory}
    (loan : CopyLoan layout p base ⟨work,2112⟩ ⟨state,2096⟩ s)
    (view : layout.Agrees s m) (plan : Policy layout p) (tick : Nat)
    (space : Space state work) (small : bs.length ≤ 300)
    (fromAddr : sourcePointer s = work + 1808) (toAddr : pointer s = state + 192)
    (len : (output s).size = bs.length) (before : Buffer initial (work + 1808) bs)
    (store : m = initial.write64 (state + 184) (BitVec.ofNat 64 bs.length)) :
    ∃ t events, Transfer layout p base s t m bs events plan tick ∧
      layout.Agrees t (published initial state bs) := by
  have buf := space.stage_length small before
  rw [← store] at buf
  obtain ⟨t,events,done⟩ := loan.invoke view plan tick (space.publish_spans small) fromAddr toAddr len buf
  have effect := done.writes
  rw [toAddr,store] at effect
  exact ⟨t,events,done,effect⟩

end Discv5.RecordBuild.RISCV64
