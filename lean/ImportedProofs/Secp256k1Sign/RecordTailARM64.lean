import ImportedProofs.Secp256k1Sign.RecordSignedRunARM64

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

structure TailEvents where
  header : List RLPHeader.ARM64.Access
  signatureBytes : List RLPBytes.ARM64.Access
  body : List Observation
  length : Nat
  publish : List Observation

def TailEvents.observe (h : TailEvents) :=
  (h.header, h.signatureBytes.map byteAccess, h.body, h.length, h.publish)

inductive RecordTail (l : LinkLayout) (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (s : State) :
    State → Option TailEvents → Prop where
  | failed (error : s.readReg64 .x0 ≠ 0) :
      RecordTail l base state work x sk m s s none
  | built {t u v out sig xs ys body trace}
      (ok : s.readReg64 .x0 = 0)
      (run : Produced l base state work x sk m sig s t u v xs ys body)
      (write : v.mem.canWrite (state + 184) 8 = true)
      (pub : Publication l x sig v out trace) :
      RecordTail l base state work x sk m s out
        (some ⟨xs,ys,body,(wire x sig).length,trace⟩)

theorem RecordTail.public {sk' m' s' out out' first second}
    (one : RecordTail l base state work x sk m s out first)
    (two : RecordTail l base state work x sk' m' s' out' second)
    (status : s.readReg64 .x0 = s'.readReg64 .x0) (release : reference x sk = reference x sk') :
    first.map TailEvents.observe = second.map TailEvents.observe := by
  cases one with
  | failed error =>
    cases two with
    | failed => rfl
    | built ok => exact (error (status.trans ok)).elim
  | built ok left write pub =>
    cases two with
    | failed error => exact (error (status.symm.trans ok)).elim
    | built _ right other pub' =>
      obtain ⟨header,signatureBytes,body,len,_⟩ := left.public right release
      have publication := Publication.public left right pub pub' write other release
      simp only [Option.map_some,TailEvents.observe,header,signatureBytes,body,len,publication]

end Discv5.RecordBuild.ARM64
