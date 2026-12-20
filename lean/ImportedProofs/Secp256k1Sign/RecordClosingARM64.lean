import ImportedProofs.Secp256k1Sign.RecordStoreEventsARM64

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

variable {initial : State} {signer : State}


abbrev PartTrace := List InstructionObservation
abbrev StoreTrace := PartTrace × PartTrace
abbrev SiteTrace := PartTrace × PartTrace × PartTrace × PartTrace

inductive StoreSeen (l : LinkLayout) (x : Input) (sig : ByteArray) (v : State) :
    State → List Observation → Option StoreTrace → Prop where
  | reject (big : 300 < (wire x sig).length) : StoreSeen l x sig v (runDecoded recordGuard v) [] none
  | release {t events} (small : (wire x sig).length ≤ 300)
      (copy : Transfer (publishEntry l v) t (wire x sig) events) :
      StoreSeen l x sig v (succeeded t) events
        (some (storeSites l (runDecoded recordGuard v) t))

inductive Closing (l : LinkLayout) (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (s : State) :
    State → Option TailEvents → Option (SiteTrace × Option StoreTrace) → Prop where
  | failed (error : s.readReg64 .x0 ≠ 0) :
      Closing l base state work x sk m s s none none
  | built {t u v out sig xs ys body trace storage}
      (ok : s.readReg64 .x0 = 0)
      (run : Produced l base state work x sk m sig s t u v xs ys body)
      (write : v.mem.canWrite (state + 184) 8 = true)
      (pub : StoreSeen l x sig v out trace storage) :
      Closing l base state work x sk m s out
        (some ⟨xs,ys,body,(wire x sig).length,trace⟩)
        (some (tailSites l s t u v,storage))

theorem RecordTail.closing {sk' m' s' out out' first second}
    (one : RecordTail l base state work x sk m s out first)
    (two : RecordTail l base state work x sk' m' s' out' second)
    (status : s.readReg64 .x0 = s'.readReg64 .x0) (release : reference x sk = reference x sk') :
    ∃ obs, Closing l base state work x sk m s out first obs ∧
      Closing l base state work x sk' m' s' out' second obs := by
  cases one with
  | failed error =>
    cases two with
    | failed other => exact ⟨none,.failed error,.failed other⟩
    | built ok => exact (error (status.trans ok)).elim
  | built ok left write pub =>
    cases two with
    | failed error => exact (error (status.symm.trans ok)).elim
    | built ok' right write' pub' =>
      have size := (left.public right release).2.2.2.1
      have sites := left.sites_public right release
      cases pub with
      | reject big =>
        cases pub' with
        | release fit => omega
        | reject big' =>
          refine ⟨_,.built ok left write (.reject big),?_⟩
          rw [sites]
          exact .built ok' right write' (.reject big')
      | release fit copy =>
        cases pub' with
        | reject big => omega
        | release fit' copy' =>
          obtain ⟨ip,sp,ptr,w,ret,stack⟩ := left.store_point write fit copy
          obtain ⟨ip',sp',ptr',w',ret',stack'⟩ := right.store_point write' fit' copy'
          have store := store_sites_public (l := l) ip ip' w w' (sp.trans sp'.symm)
            (ptr.trans ptr'.symm) (ret.trans ret'.symm) (stack.trans stack'.symm)
          refine ⟨_,.built ok left write (.release fit copy),?_⟩
          rw [sites,store]
          exact .built ok' right write' (.release fit' copy')

end Discv5.RecordBuild.ARM64
