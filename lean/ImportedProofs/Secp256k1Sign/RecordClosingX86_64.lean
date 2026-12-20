import ImportedProofs.Secp256k1Sign.RecordStoreEventsX86_64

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

variable {initial : Cpu} {signer : Cpu}


abbrev PartTrace := List Crypto.X86_64.Event
abbrev StoreTrace := PartTrace × PartTrace
abbrev SiteTrace := PartTrace × PartTrace × PartTrace × PartTrace

inductive StoreSeen (g : Grants) (l : LinkLayout) (base : Address) (x : Input) (sig : ByteArray) (v : Cpu) :
    Cpu → List Observation → Option StoreTrace → Prop where
  | reject (big : 300 < (wire x sig).length) : StoreSeen g l base x sig v (execute recordGuard v) [] none
  | release {t events} (small : (wire x sig).length ≤ 300)
      (copy : Transfer g (publishEntry l base (execute recordGuard v)) t (wire x sig) events) :
      StoreSeen g l base x sig v (step successOp t) events
        (some (storeSites l (execute recordGuard v) t))

inductive Closing (a : RLPHeader.X86_64.Authority) (b : RLPBytes.X86_64.Authority) (g : Grants)
    (l : LinkLayout) (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (s : Cpu) :
    Cpu → Option TailEvents → Option (SiteTrace × Option StoreTrace) → Prop where
  | failed (error : s.regs.rax ≠ 0) :
      Closing a b g l base state work x sk m s s none none
  | built {t u v out sig xs ys body trace storage}
      (ok : s.regs.rax = 0)
      (run : Produced a b g l base state work x sk m sig s t u v xs ys body)
      (pub : StoreSeen g l base x sig v out trace storage) :
      Closing a b g l base state work x sk m s out
        (some ⟨xs,ys,body,(wire x sig).length,trace⟩)
        (some (tailSites l s t u v,storage))

theorem RecordTail.closing {sk' m' s' out out' first second a' b' g'}
    (one : RecordTail a b g l base state work x sk m s out first)
    (two : RecordTail a' b' g' l base state work x sk' m' s' out' second)
    (target : canonical (base + 327) = true)
    (status : s.regs.rax = s'.regs.rax) (release : reference x sk = reference x sk') :
    ∃ obs, Closing a b g l base state work x sk m s out first obs ∧
      Closing a' b' g' l base state work x sk' m' s' out' second obs := by
  cases one with
  | failed error =>
    cases two with
    | failed other => exact ⟨none,.failed error,.failed other⟩
    | built ok => exact (error (status.trans ok)).elim
  | built ok left pub =>
    cases two with
    | failed error => exact (error (status.symm.trans ok)).elim
    | built ok' right pub' =>
      have size := (left.public right release).2.2.2.1
      have sites := left.sites_public right
      cases pub with
      | reject big =>
        cases pub' with
        | release fit => omega
        | reject big' =>
          refine ⟨_,.built ok left (.reject big),?_⟩
          rw [sites]
          exact .built ok' right (.reject big')
      | release fit copy =>
        cases pub' with
        | reject big => omega
        | release fit' copy' =>
          obtain ⟨ip,sp,ptr,live,ret⟩ := left.store_point target fit copy
          obtain ⟨ip',sp',ptr',live',ret'⟩ := right.store_point target fit' copy'
          have store := store_sites_public (l := l) (ip.trans ip'.symm) (sp.trans sp'.symm)
            (ptr.trans ptr'.symm) live live' (ret.trans ret'.symm)
          refine ⟨_,.built ok left (.release fit copy),?_⟩
          rw [sites,store]
          exact .built ok' right (.release fit' copy')

end Discv5.RecordBuild.X86_64
