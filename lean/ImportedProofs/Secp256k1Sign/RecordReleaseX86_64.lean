import ImportedProofs.Secp256k1Sign.RecordFinishX86_64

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

attribute [local irreducible] reference

theorem Publication.public {m' sk' sig' s' t' u' v' xs' ys' events' a' b' g' out out' first second}
    (one : Produced a b g l base state work x sk m sig s t u v xs ys events)
    (two : Produced a' b' g' l base state work x sk' m' sig' s' t' u' v' xs' ys' events')
    (left : Publication g l base x sig v out first) (right : Publication g' l base x sig' v' out' second)
    (target : canonical (base + 327) = true)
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
      obtain ⟨dst,src,len,top,ra⟩ := one.publish_args target small
      obtain ⟨dst',src',len',top',ra'⟩ := two.publish_args target fit
      rw [size] at len
      exact copy.public copy' ⟨rfl,dst.trans dst'.symm,src.trans src'.symm,len.trans len'.symm,
        top.trans top'.symm,ra.trans ra'.symm⟩

end Discv5.RecordBuild.X86_64
