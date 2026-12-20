import ImportedProofs.Secp256k1Sign.RecordSignedRunX86_64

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

structure TailEvents where
  header : List RLPHeader.X86_64.Access
  signatureBytes : List RLPBytes.X86_64.Access
  body : List Observation
  length : Nat
  publish : List Observation

def TailEvents.observe (h : TailEvents) :=
  (h.header, h.signatureBytes.map byteAccess, h.body, h.length, h.publish)

inductive RecordTail (a : RLPHeader.X86_64.Authority) (b : RLPBytes.X86_64.Authority) (g : Grants)
    (l : LinkLayout) (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (s : Cpu) :
    Cpu → Option TailEvents → Prop where
  | failed (error : s.regs.rax ≠ 0) :
      RecordTail a b g l base state work x sk m s s none
  | built {t u v out sig xs ys body trace}
      (ok : s.regs.rax = 0)
      (run : Produced a b g l base state work x sk m sig s t u v xs ys body)
      (pub : Publication g l base x sig v out trace) :
      RecordTail a b g l base state work x sk m s out
        (some ⟨xs,ys,body,(wire x sig).length,trace⟩)

theorem RecordTail.public {sk' m' s' out out' first second a' b' g'}
    (one : RecordTail a b g l base state work x sk m s out first)
    (two : RecordTail a' b' g' l base state work x sk' m' s' out' second)
    (target : canonical (base + 327) = true)
    (status : s.regs.rax = s'.regs.rax) (release : reference x sk = reference x sk') :
    first.map TailEvents.observe = second.map TailEvents.observe := by
  cases one with
  | failed error =>
    cases two with
    | failed => rfl
    | built ok => exact (error (status.trans ok)).elim
  | built ok left pub =>
    cases two with
    | failed error => exact (error (status.symm.trans ok)).elim
    | built _ right pub' =>
      obtain ⟨header,signatureBytes,body,len,_⟩ := left.public right release
      have publication := Publication.public left right pub pub' target release
      simp only [Option.map_some,TailEvents.observe,header,signatureBytes,body,len,publication]

end Discv5.RecordBuild.X86_64
