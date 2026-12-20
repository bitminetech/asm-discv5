import ImportedProofs.Secp256k1Sign.RecordFinishX86_64
import ImportedProofs.Secp256k1Sign.RecordWritten
import ImportedProofs.Secp256k1Sign.RecordBuiltUpdateX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants Observation)
variable {s t u : Cpu} {xs : List RLPHeader.X86_64.Access}
    {ys : List RLPBytes.X86_64.Access} {a : RLPHeader.X86_64.Authority}
    {b : RLPBytes.X86_64.Authority} {g : Grants}

variable {v : Cpu} {events : List Observation}

theorem Produced.final_update {out trace} (h : Produced a b g l base state work x sk m sig s t u v xs ys events)
    (target : canonical (base + 327) = true)
    (publishedRun : Publication g l base x sig v out trace) :
    RecordWrite state work true (byteView s.mem) (byteView out.mem) := by
  refine (h.local_write.record state).trans ?_
  have cursor : v.regs.rax = v.regs.r12 + BitVec.ofNat 64 (wire x sig).length := by rw [h.dest,h.cursor]
  obtain ⟨mem,top,live,st,_,_⟩ := final_guard h.candidate h.pc h.copy.transfer.live target cursor
  cases publishedRun with
  | reject => rw [mem];exact Update.refl _ _
  | @release t events small copy =>
    obtain ⟨_,_,same,_⟩ := success_step copy.live
    rw [same,copy.writes,(h.publish_args target small).1]
    refine Update.trans ?_ (data_write state work true _ small)
    obtain ⟨_,_,sp,_,store,_⟩ := Discv5.RecordBuild.X86_64.publish_args live
    let q := execute recordGuard v
    change RecordWrite _ _ _ _ (byteView ((execute publishArgs q).mem.writeSize .q
      ((execute publishArgs q).regs.rsp - 8#64) _))
    unfold q
    rw [store,sp,top,h.stack,st,h.ptr,mem]
    refine Update.trans ?_ ((return_write _ _ _).record state)
    rw [Crypto.X86_64.byteView_write64]
    exact length_write _ _ _ _ _

end Discv5.RecordBuild.X86_64
