import ImportedProofs.Secp256k1Sign.RecordIssueARM64
import ImportedProofs.Secp256k1Sign.RecordStartRunARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Discv5.IDSign.ARM64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 (CallWords CallTrace)
variable {s t : State} {copy sha keccak : Address} {calls : CallWords} {seen : CallTrace}
    {fast os} {c d : Nested fast os (target l base .sign)}

open Discv5.Copy.ARM64 (Observation)
variable {i u v : State} {xs : List RLPHeader.ARM64.Access} {ys : List Observation}

structure Enclosed (l : LinkLayout) (base state work : Address)
    (x : Input) (sk : Vector UInt8 32) (i s t u : State)
    (xs : List RLPHeader.ARM64.Access) (ys : List Observation) : Prop where
  measure : Measured base state work x sk i s
  small : (payload x).length ≤ 233
  header : ListRun l base state work .content x s t xs
  body : AppendRun l base state work .content x [] t u ys
  kept : StateKept i.mem u.mem state
  stateReg : t.readReg64 .x19 = state
  count : t.readReg64 .x20 = BitVec.ofNat 64 (payload x).length

theorem Measured.enclose (h : Measured base state work x sk i s)
    (fit : (payload x).length ≤ 233) (space : Space state work)
    (header : HeaderWindow state work (listCall l base .content s))
    (loan : ∀ t xs, ListRun l base state work .content x s t xs →
      CopyLoan (scratchInput work) (scratchOutput work) (bodyCall l base .content t)) :
    ∃ t u xs ys, Enclosed l base state work x sk i s t u xs ys := by
  obtain ⟨t,xs,first⟩ := list_run (h.proceed fit) h.stack fit h.size h.prior header
  obtain ⟨u,ys,next⟩ := first.append_content space h.size (loan t xs first)
  exact ⟨t,u,xs,ys,h,fit,first,next,h.kept.trans (first.written.kept.trans next.result.kept),
    first.stateReg.trans h.ptr,first.count.trans h.size⟩

theorem Enclosed.digest (h : Enclosed l base state work x sk i s t u xs ys)
    (room : HashSpace state work (Hash.ARM64.stackOwned (digestCall l u)).Contains)
    (grant : Hash.ARM64.Entry (target l base .digest) copy sha keccak calls (digestCall l u)) :
    ∃ v events, HashRun l base state work copy sha keccak calls x u v events :=
  hash_run h.body h.small h.stateReg h.count room grant

theorem Enclosed.issue (h : Enclosed l base state work x sk i s t u xs ys)
    (data : StateInput i.mem state x sk)
    (digest : HashRun l base state work copy sha keccak calls x u v seen)
    (call : c.cpu = signCall l v) : Issued l base state work x sk i.mem v c :=
  digest.issue data h.kept call

end Discv5.RecordBuild.ARM64
