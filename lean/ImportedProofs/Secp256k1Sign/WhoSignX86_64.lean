import ImportedProofs.Secp256k1Sign.WhoSign
import ImportedProofs.Secp256k1Sign.WhoPrepareX86_64
import Equal.Discv5IDSignX86_64

namespace Discv5.OnWhoareyou.X86_64.Sign

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.ChaCha20.X86_64 (execute)
open IDVerify.X86_64.CallerABI (returnPC)
open Discv5.IDSign.X86_64
open Discv5.Imported.Secp256k1Sign.Supplier (status)

set_option maxHeartbeats 2500000
set_option maxRecDepth 34000
attribute [local irreducible] publicKey ephemeral IDSign.reference DeriveKeys.reference

variable {i k : Input} {j : Nat} {s t : Cpu} {u v : Vector UInt8 33}
  {layout : IDSign.X86_64.LinkLayout} {base : Val}

structure Args (i : Input) (j : Nat) (u : Vector UInt8 33) (s : Cpu) : Prop where
  key : s.regs.get .rdi = i.layout.state
  challenge : s.regs.get .rsi = i.layout.scratch.base + 688
  ephemeral : s.regs.get .rdx = i.layout.scratch.base + 13128
  destination : s.regs.get .rcx = request i j
  output : s.regs.get .r8 = signature i
  data : SignData i j u (byteView s.mem)

theorem Args.input (a : Args i j u s) : inputs s = signing i u := by
  apply a.data.input
  · rw [caller_key_bytes,a.key]
  · rw [caller_challenge_bytes,a.challenge]
  · rw [caller_ephemeral_bytes,a.ephemeral]
  · rw [caller_destination_bytes,a.destination]

theorem Args.public (a : Args i j u s) (b : Args k j v t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (link : returnPC s = returnPC t) (pub : SigningPublic i k) :
    IDSign.X86_64.PublicInput s t := by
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

variable {c d : Invocation layout base}

theorem pair (link : returnPC c.cpu = returnPC d.cpu)
    (pc : c.cpu.rip = d.cpu.rip) (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (a : Args i j u c.cpu) (b : Args k j v d.cpu)
    (pub : SigningPublic i k) (w : waiting i = some j) (one : publicKey (ephemeral i) = some u)
    (two : publicKey (ephemeral k) = some v) (ok : (DeriveKeys.reference (derivation i j)).isSome = true)
    (e : c.Environment) (f : d.Environment) (x y : Nat) :
    ∃ out other trace, c.Scheduled e x trace out ∧ d.Scheduled f y trace other ∧
      Post c.outer c.cpu out ∧ stablePlatform out = stablePlatform c.cpu ∧
      Post d.outer d.cpu other ∧ stablePlatform other = stablePlatform d.cpu := by
  have release : status (IDSign.reference (inputs c.cpu)) = status (IDSign.reference (inputs d.cpu)) := by
    rw [a.input,b.input]
    exact pub.code j w u v one two ok
  obtain ⟨trace,out,other,left,right,first,st,second,st'⟩ :=
    c.resources.public d.resources e f x y (a.public b pc sp link pub) release
  exact ⟨out,other,trace,⟨left,first.pc,left.first c.continuation⟩,
    ⟨right,second.pc,right.first d.continuation⟩,first,st,second,st'⟩

theorem branch {scope} (args : Args i j u s) (r : Post scope s t)
    (l : OnWhoareyou.X86_64.LinkLayout) (start : Val) (link : returnPC s = start + 222)
    (target : canonical (start + 593) = true) :
    Signed i u (byteView s.mem) (byteView t.mem) t.regs.rax ∧
    let next := execute (block l (.test .signed)) t
    next.rip = start + (if (IDSign.reference (signing i u)).isOk then 231 else 593) ∧
      next.ms = none ∧ next.regs = t.regs ∧ next.mem = t.mem ∧ next.flags.df = t.flags.df := by
  have fail := r.failure
  have good := r.success
  have code := r.code
  rw [args.input,args.output] at fail good
  rw [args.input] at code
  have data : Signed i u (byteView s.mem) (byteView t.mem) t.regs.rax := by
    refine ⟨code,?_,?_⟩
    · intro bad n
      rw [byteView_read,byteView_read]
      exact fail bad n
    · intro b eq
      refine ⟨(good b eq).1,fun n => ?_⟩
      rw [byteView_read]
      exact (good b eq).2 n
  have step := signed_check l t start r.live (r.pc.trans link) target
  rw [if_congr data.ok rfl rfl] at step
  exact ⟨data,step⟩

end Discv5.OnWhoareyou.X86_64.Sign
