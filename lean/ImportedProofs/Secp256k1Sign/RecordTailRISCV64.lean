import ImportedProofs.Secp256k1Sign.RecordSignedRunRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (link textRegion)

variable {s t u : CPU} {a b c d n : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {xs : List RLPHeader.RISCV64.Access} {ys : List RLPBytes.RISCV64.Access}
    {plan env : Policy layout p} {tick now : Nat}

open Discv5.Reseed.RISCV64 (applyHistory_system applyHistory_frame)
variable {initial v : CPU} {entered start f : RegisterMachine} {events : List Copy.RISCV64.Access}

variable {signer : CPU}

structure TailEvents where
  header : List RLPHeader.RISCV64.Access
  signatureBytes : List RLPBytes.RISCV64.Access
  body : List Copy.RISCV64.Access
  length : Nat
  publish : List Copy.RISCV64.Access

def TailEvents.observe (h : TailEvents) :=
  (h.header, h.signatureBytes.map byteAccess, h.body, h.length, h.publish)

def TailEvents.endTick (h : TailEvents) (l : LinkLayout) (tick : Nat) :=
  let check := payloadTick l tick h.header h.signatureBytes + h.body.length
  if h.length ≤ 300 then copyTick l check + h.publish.length + (slice l 78 1).length
  else storeTick l check

inductive RecordTail (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Address) (x : Input) (sk : Vector UInt8 32) (m : Arm64.Memory)
    (initial : CPU) (entered : RegisterMachine) (plan : Policy layout p) (tick : Nat)
    (s : CPU) (start : RegisterMachine) :
    CPU → RegisterMachine → Option TailEvents → Prop where
  | failed (error : s.reg 10 ≠ 0) :
      RecordTail layout p l state work x sk m initial entered plan tick s start s start none
  | built {v f out last sig xs ys body trace}
      (ok : s.reg 10 = 0)
      (run : Produced layout p l state work x sk m sig initial entered plan tick s start v f xs ys body)
      (pub : Publication layout p l state work x sig plan (payloadTick l tick xs ys + body.length)
        v (resumeAt plan (payloadTick l tick xs ys) body f) out last trace) :
      RecordTail layout p l state work x sk m initial entered plan tick s start out last
        (some ⟨xs,ys,body,(wire x sig).length,trace⟩)

theorem RecordTail.public {sk' m' s' out out' first second initial' entered' start' last last'}
    (one : RecordTail layout p l state work x sk m initial entered plan tick s start out last first)
    (two : RecordTail layout p l state work x sk' m' initial' entered' env now s' start' out' last' second)
    (status : s.reg 10 = s'.reg 10) (release : reference x sk = reference x sk') :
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
      have publication := Publication.public left right pub pub' release
      simp only [Option.map_some,TailEvents.observe,header,signatureBytes,body,len,publication]

end Discv5.RecordBuild.RISCV64
