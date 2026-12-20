import ImportedProofs.Secp256k1Sign.RecordSignConnectX86_64
import ImportedProofs.Secp256k1Sign.RecordStartStorageX86_64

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

theorem HashRun.stable_bytes (hashed : HashRun a l base state work sha keccak sh kw x u v seen)
    (room : SignSpace state work 1992) :
    ∀ q, ¬storage work 1992 56 q → v.mem.read q = (digestCall l base u).mem.read q := by
  intro q outside
  have away : ¬workspace (work) false q := by
    rintro (⟨j,hj,eq⟩ | ⟨no,_⟩)
    · exact outside (.inr ⟨j,by omega,eq⟩)
    · contradiction
  have frame := (_root_.X86_64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ _ _ hashed.entry hashed.run).1
  have stack : ¬(writableStack (digestCall l base u)).Contains q := by
    rw [writableStack,show (digestCall l base u).regs.get .rsp = work - 8 from hashed.top]
    intro hit
    obtain ⟨j,hj,rfl⟩ := contains_offset hit
    apply outside
    apply storage_slice room 912 (by decide)
    bv_omega
  have eq := frame q stack (by
    change ¬(⟨(digestCall l base u).regs.rdx,32⟩ : Crypto.Baseline.Region).Contains q
    rw [hashed.dst];exact skip_digest away)
  exact eq


theorem stable_view (work : Val) (u v : Mem)
    (same : ∀ q, ¬storage work 1992 56 q → v.read q = u.read q) :
    RecordBuild.Stable work 1992 56 (byteView u) (byteView v) := by
  refine ⟨?_,fun _ => rfl,fun q n read => (byteView_rights v u q n).trans read⟩
  intro q off
  simp only [byteView,Arm64.Memory.ofFn,same q off]

theorem Enclosed.sign_storage (h : Enclosed aH g l base state (workPtr i) x sk i s t u xs ys)
    (hashed : HashRun a l base state (workPtr i) sha keccak sh kw x u v seen)
    (room : SignSpace state (workPtr i) 1992) :
    RecordBuild.Stable (workPtr i) 1992 56 (byteView s.mem) (byteView (signCall l base v).mem) := by
  have first : RecordBuild.Stable (workPtr i) 1992 56 (byteView s.mem) (byteView u.mem) :=
    widen_local h.local_write room (by intro;decide)
  apply first.trans
  have cursor : u.regs.rax = u.regs.rsp + 1408 + BitVec.ofNat 64 (content x).length := by
    rw [h.body.stack];exact h.body.result.next
  obtain ⟨_,_,mem,sp,_⟩ := digest_args h.body.transfer.live cursor
  have step : LocalWrite (workPtr i) true (byteView u.mem) (byteView (digestCall l base u).mem) := by
    change LocalWrite _ _ _ (byteView ((execute digestArgs u).mem.writeSize .q
      ((execute digestArgs u).regs.rsp - 8#64) _))
    rw [mem,sp,h.body.stack]
    exact return_write _ _ _
  have after : LocalWrite (workPtr i) true (byteView v.mem) (byteView (signCall l base v).mem) := by
    obtain ⟨_,_,ram,stack,_⟩ := sign_args hashed.live
    change LocalWrite _ _ _ (byteView ((execute signArgs v).mem.writeSize .q
      ((execute signArgs v).regs.rsp - 8#64) _))
    rw [ram,stack,hashed.stack]
    exact return_write _ _ _
  have startCall : RecordBuild.Stable (workPtr i) 1992 56 (byteView u.mem) (byteView (digestCall l base u).mem) :=
    widen_local step room (by intro;decide)
  have finishCall : RecordBuild.Stable (workPtr i) 1992 56 (byteView v.mem) (byteView (signCall l base v).mem) :=
    widen_local after room (by intro;decide)
  have hash := stable_view _ _ _ (hashed.stable_bytes room)
  exact startCall.trans (hash.trans finishCall)

end Discv5.RecordBuild.X86_64
