import ImportedProofs.Secp256k1Sign.RecordOffset
import ImportedProofs.Secp256k1Sign.RecordSavedUpdateX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open Discv5.IDSign.X86_64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open X86
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute)
variable {s t : Cpu} {a : Crypto.Baseline.Authority} {sha keccak : Address} {sh kw : UInt32} {seen : List Event}
    {fast os} {c d : Nested fast os (base + BitVec.ofInt 64 (targetOffset l .sign))}

open Discv5.Copy.X86_64 (Observation Grants)
variable {i u v : Cpu} {xs : List RLPHeader.X86_64.Access} {ys : List Observation}
    {aH : RLPHeader.X86_64.Authority} {g : Grants}

open Discv5.Hash.X86_64 (writableStack)

theorem skip_stack (s t : Cpu) (top : t.regs.rsp = workPtr s - 8)
    (q : Discv5.Baseline.Address) (hit : savedAt s q) :
    ¬(writableStack t).Contains q := by
  obtain ⟨i,hi,rfl⟩ := hit
  rw [writableStack,show t.regs.get .rsp = workPtr s - 8 from top,workPtr]
  intro h
  obtain ⟨j,hj,eq⟩ := contains_offset h
  change s.regs.rsp - 48#64 + BitVec.ofNat 64 i = _ at eq
  bv_omega

theorem Enclosed.saved_hash (h : Enclosed aH g l base state (workPtr i) x sk i s t u xs ys)
    (prior : Saved i s)
    (hashed : HashRun a l base state (workPtr i) sha keccak sh kw x u v seen) :
    Saved i v := by
  have kept := prior.local_write h.local_write
  apply kept.keep
  intro q hit
  have off := saved_off _ _ hit
  have stack := skip_stack _ _ hashed.top _ hit
  have away := skip_digest off
  have frame := (_root_.X86_64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ _ _ hashed.entry hashed.run).1
  have result := frame q stack (by
    change ¬(⟨(digestCall l base u).regs.rdx,32⟩ : Crypto.Baseline.Region).Contains q
    rw [hashed.dst];exact away)
  have cursor : u.regs.rax = u.regs.rsp + 1408 + BitVec.ofNat 64 (content x).length := by
    rw [h.body.stack];exact h.body.result.next
  obtain ⟨_,_,mem,sp,_⟩ := digest_args h.body.transfer.live cursor
  have step : LocalWrite (workPtr i) true (byteView u.mem) (byteView (digestCall l base u).mem) := by
    change LocalWrite _ _ _ (byteView ((execute digestArgs u).mem.writeSize .q
      ((execute digestArgs u).regs.rsp - 8#64) _))
    rw [mem,sp,h.body.stack]
    exact return_write _ _ _
  refine Eq.trans ?_ (step.outside q off)
  simp only [byteView,Arm64.Memory.ofFn,result]

end Discv5.RecordBuild.X86_64
