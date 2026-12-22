import ImportedProofs.Secp256k1Sign.WhoSign
import ImportedProofs.Secp256k1Sign.WhoPrepareARM64
import Equal.Discv5IDSignARM64

namespace Discv5.OnWhoareyou.ARM64.Sign

open Arm64 Crypto.ARM64.Imported
open IDVerify.ARM64 (readVector_octets)
open Discv5.IDSign.ARM64
open Discv5.Imported.Secp256k1Sign.Supplier (status)

set_option maxHeartbeats 2500000
set_option maxRecDepth 34000
attribute [local irreducible] publicKey ephemeral IDSign.reference DeriveKeys.reference

variable {i k : Input} {j : Nat} {s t : State} {u v : Vector UInt8 33}
  {layout : IDSign.ARM64.LinkLayout}

structure Args (i : Input) (j : Nat) (u : Vector UInt8 33) (s : State) : Prop where
  key : s.readReg64 .x0 = i.layout.state
  challenge : s.readReg64 .x1 = i.layout.scratch.base + 688
  ephemeral : s.readReg64 .x2 = i.layout.scratch.base + 13128
  destination : s.readReg64 .x3 = request i j
  output : s.readReg64 .x4 = signature i
  data : SignData i j u s.mem

theorem Args.input (a : Args i j u s) : inputs s = signing i u := by
  apply a.data.input
  · rw [← a.key]
    exact readVector_octets _ _ _
  · rw [← a.challenge]
    exact readVector_octets _ _ _
  · rw [← a.ephemeral]
    exact readVector_octets _ _ _
  · rw [← a.destination]
    exact readVector_octets _ _ _

theorem Args.public (a : Args i j u s) (b : Args k j v t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (link : s.readReg64 .lr = t.readReg64 .lr) (pub : SigningPublic i k) :
    IDSign.ARM64.PublicGeometry s t := by
  have slot : request i j = request k j := by
    change i.layout.state + BitVec.ofNat 64 (233136 + 152*j) =
      k.layout.state + BitVec.ofNat 64 (233136 + 152*j)
    rw [pub.state]
  refine ⟨pc,sp,link,?_,?_,?_,?_,?_⟩
  · rw [a.key,b.key,pub.state]
  · rw [a.challenge,b.challenge,pub.context]
  · rw [a.ephemeral,b.ephemeral,pub.context]
  · rw [a.destination,b.destination,slot]
  · rw [a.output,b.output,signature,signature,pub.context]

variable {c d : Invocation layout}

theorem pair (link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr)
    (pc : c.cpu.pc = d.cpu.pc) (sp : c.cpu.sp = d.cpu.sp)
    (a : Args i j u c.cpu) (b : Args k j v d.cpu)
    (pub : SigningPublic i k) (w : waiting i = some j) (one : publicKey (ephemeral i) = some u)
    (two : publicKey (ephemeral k) = some v) (ok : (DeriveKeys.reference (derivation i j)).isSome = true)
    (e : c.Environment) (f : d.Environment) (x y : Nat) :
    ∃ out other trace, c.Scheduled e x trace out ∧ d.Scheduled f y trace other ∧
      (∃ rc, IDSign.ARM64.Returned c.cpu out rc) ∧ (∃ rc, IDSign.ARM64.Returned d.cpu other rc) ∧
      trace.length ≤ budget layout c.cpu := by
  have release : status (IDSign.reference (inputs c.cpu)) = status (IDSign.reference (inputs d.cpu)) := by
    rw [a.input,b.input]
    exact pub.code j w u v one two ok
  obtain ⟨before,middle,after,p,q,r,s,out,other,left,right,first,second,_⟩ :=
    c.resources.public d.resources c.fpcr d.fpcr e f x y c.separation d.separation
      (a.public b pc sp link pub) release
  exact ⟨out,other,before ++ middle ++ after,
    ⟨⟨before,middle,after,p,r,left,rfl⟩,first.pc,left.first c.separation⟩,
    ⟨⟨before,middle,after,q,s,right,rfl⟩,second.pc,right.first d.separation⟩,
    ⟨_,first⟩,⟨_,second⟩,left.bound⟩

theorem branch {rc} (args : Args i j u s) (r : IDSign.ARM64.Returned s t rc)
    (l : OnWhoareyou.ARM64.LinkLayout) (base : BitVec 64) (link : s.readReg64 .lr = base + 220) :
    Signed i u s.mem t.mem (t.readReg64 .x0) ∧
    runDecoded (block l (.test .signed)) t =
      t.setPC (base + if (IDSign.reference (signing i u)).isOk then 224 else 556) := by
  have result := r.output
  have code := r.result
  rw [args.input,args.output] at result
  rw [args.input] at code
  have data : Signed i u s.mem t.mem (t.readReg64 .x0) :=
    ⟨code,fun bad n => read8_of_cell _ (result.failure bad n),result.success⟩
  have ok : t.readReg64 .x0 = 0#64 ↔ (IDSign.reference (signing i u)).isOk = true := data.ok
  refine ⟨data,?_⟩
  rw [signed_check l t base (r.pc.trans link),if_congr ok rfl rfl]

end Discv5.OnWhoareyou.ARM64.Sign
