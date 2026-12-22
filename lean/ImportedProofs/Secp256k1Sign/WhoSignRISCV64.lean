import ImportedProofs.Secp256k1Sign.WhoSign
import ImportedProofs.Secp256k1Sign.WhoPrepareRISCV64
import Equal.Discv5IDSignRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Sign

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.IDSign.RISCV64
open Discv5.Imported.Secp256k1Sign.Supplier (status)

set_option maxHeartbeats 2500000
set_option maxRecDepth 34000
attribute [local irreducible] publicKey ephemeral IDSign.reference DeriveKeys.reference

variable {i k : Input} {j : Nat} {s t : CPU} {u v : Vector UInt8 33}
  {layout : IDSign.RISCV64.LinkLayout}

structure Args (i : Input) (j : Nat) (u : Vector UInt8 33) (s : CPU) : Prop where
  key : s.reg 10 = i.layout.state
  challenge : s.reg 11 = i.layout.scratch.base + 688
  ephemeral : s.reg 12 = i.layout.scratch.base + 13128
  destination : s.reg 13 = request i j
  output : s.reg 14 = signature i
  data : SignData i j u s.mem

theorem Args.input (a : Args i j u s) : inputs s = signing i u := by
  apply a.data.input
  · rw [caller_key_bytes,a.key]
  · rw [caller_challenge_bytes,a.challenge]
  · rw [caller_ephemeral_bytes,a.ephemeral]
  · rw [caller_destination_bytes,a.destination]

theorem Args.public (a : Args i j u s) (b : Args k j v t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (pub : SigningPublic i k) :
    IDSign.RISCV64.PublicInput s t := by
  have slot : request i j = request k j := by
    change i.layout.state + BitVec.ofNat 64 (233136 + 152*j) =
      k.layout.state + BitVec.ofNat 64 (233136 + 152*j)
    rw [pub.state]
  refine ⟨pc,sp,?_,?_,?_,?_,?_⟩
  · rw [a.key,b.key,pub.state]
  · rw [a.challenge,b.challenge,pub.context]
  · rw [a.ephemeral,b.ephemeral,pub.context]
  · rw [a.destination,b.destination,slot]
  · rw [a.output,b.output,signature,signature,pub.context]

variable {c d : Invocation layout}

theorem pair
    (pc : c.cpu.pc = d.cpu.pc) (sp : c.cpu.reg 2 = d.cpu.reg 2)
    (a : Args i j u c.cpu) (b : Args k j v d.cpu)
    (pub : SigningPublic i k) (w : waiting i = some j) (one : publicKey (ephemeral i) = some u)
    (two : publicKey (ephemeral k) = some v) (ok : (DeriveKeys.reference (derivation i j)).isSome = true)
    (e : c.Environment) (f : d.Environment) (x y : Nat) :
    ∃ out other l r trace steps, c.Scheduled e x trace steps out l ∧ d.Scheduled f y trace steps other r := by
  apply scheduled_pair
  refine ⟨a.public b pc sp pub,?_⟩
  rw [a.input,b.input]
  exact pub.code j w u v one two ok

theorem branch {e x trace steps out} (args : Args i j u c.cpu)
    (r : c.Scheduled e x trace steps out t) (start : Addr) (link : c.cpu.reg 1 = start + 214) :
    Signed i u c.cpu.mem t.mem (t.reg 10) ∧
    signedTest.step t =
      {t with pc := start + if (IDSign.reference (signing i u)).isOk then 218 else 510} := by
  have result := r.1.post.2.2.2
  have code := result.code
  have fail := result.failure
  have good := result.success
  rw [args.input,args.output] at fail good
  rw [args.input] at code
  have data : Signed i u c.cpu.mem t.mem (t.reg 10) := ⟨code,fail,good⟩
  have ok : t.reg 10#5 = 0#64 ↔ (IDSign.reference (signing i u)).isOk = true := data.ok
  refine ⟨data,?_⟩
  have pc : t.pc = c.cpu.reg 1 := Option.some.inj (r.1.post.1.regs.pc.symm.trans r.2.1)
  rw [signed_check t start (pc.trans link),if_congr ok rfl rfl]

end Discv5.OnWhoareyou.RISCV64.Sign
