import ImportedProofs.Secp256k1Sign.RecordIssueX86_64
import ImportedProofs.Secp256k1Sign.RecordStartRunX86_64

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

structure Enclosed (aH : RLPHeader.X86_64.Authority) (g : Grants) (l : LinkLayout) (base state work : Address)
    (x : Input) (sk : Vector UInt8 32) (i s t u : Cpu)
    (xs : List RLPHeader.X86_64.Access) (ys : List Observation) : Prop where
  measure : Measured base state work x sk i s
  small : (payload x).length ≤ 233
  header : ListRun aH l base state work .content x s t xs
  body : AppendRun g l base state work .content x [] t u ys
  kept : StateKept (byteView i.mem) (byteView u.mem) state
  stateReg : t.regs.rbx = state
  count : t.regs.rbp = BitVec.ofNat 64 (payload x).length

theorem Measured.enclose (h : Measured base state work x sk i s)
    (fit : (payload x).length ≤ 233) (space : Space state work) (slot : ReturnSpace state work work)
    (header : HeaderWindow aH state work (listCall l base .content s))
    (loan : ∀ t xs, ListRun aH l base state work .content x s t xs →
      CopyLoan g (scratchInput work) (scratchOutput work) (bodyCall l base .content t)) :
    ∃ t u xs ys, Enclosed aH g l base state work x sk i s t u xs ys := by
  obtain ⟨t,xs,first⟩ := list_run (h.proceed fit) h.stack h.live fit h.size h.prior (by rw [h.stack];exact slot) header
  obtain ⟨u,ys,next⟩ := first.append_content space h.size (by rw [first.stack];exact slot) (loan t xs first)
  exact ⟨t,u,xs,ys,h,fit,first,next,(h.kept.trans first.frame).trans (first.written.kept.trans next.result.kept),
    first.stateReg.trans h.ptr,first.count.trans h.size⟩

theorem Enclosed.digest (h : Enclosed aH g l base state work x sk i s t u xs ys) (slot : ReturnSpace state work work)
    (room : HashSpace state work (Hash.X86_64.writableStack (digestCall l base u)).Contains)
    (grant : Hash.X86_64.Entry (hashPC l base) sha keccak sh kw (digestCall l base u) (content x).length a) :
    ∃ v events, HashRun a l base state work sha keccak sh kw x u v events :=
  hash_run h.body h.small h.stateReg h.count (by rw [h.body.stack];exact slot) room grant

theorem Enclosed.issue (h : Enclosed aH g l base state work x sk i s t u xs ys)
    (data : StateInput (byteView i.mem) state x sk)
    (digest : HashRun a l base state work sha keccak sh kw x u v seen) (slot : ReturnSpace state work work)
    (call : c.cpu = signCall l base v) : Issued l base state work x sk (byteView i.mem) v c :=
  digest.issue data h.kept (by rw [digest.stack];exact slot) call

end Discv5.RecordBuild.X86_64
