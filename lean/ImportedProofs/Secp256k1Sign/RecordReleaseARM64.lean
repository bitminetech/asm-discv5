import ImportedProofs.Secp256k1Sign.RecordFinishARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

attribute [local irreducible] reference

theorem Publication.public {m' sk' sig' s' t' u' v' xs' ys' events' out out' first second}
    (one : Produced l base state work x sk m sig s t u v xs ys events)
    (two : Produced l base state work x sk' m' sig' s' t' u' v' xs' ys' events')
    (left : Publication l x sig v out first) (right : Publication l x sig' v' out' second)
    (write : v.mem.canWrite (state + 184) 8 = true) (other : v'.mem.canWrite (state + 184) 8 = true)
    (release : reference x sk = reference x sk') : first = second := by
  have size := (one.public two release).2.2.2.1
  cases left with
  | reject big =>
    cases right with
    | reject => rfl
    | release fit => omega
  | release small copy =>
    cases right with
    | reject big => omega
    | release fit copy' =>
      obtain ⟨pc,ra,top,dst,src,len⟩ := one.publish_args write small
      obtain ⟨pc',ra',top',dst',src',len'⟩ := two.publish_args other fit
      rw [size] at len
      apply copy.public copy'
      refine ⟨pc.trans pc'.symm,dst.trans dst'.symm,src.trans src'.symm,?_,top.trans top'.symm,ra.trans ra'.symm⟩
      rw [Copy.ARM64.size,Copy.ARM64.size,len,len']

end Discv5.RecordBuild.ARM64
