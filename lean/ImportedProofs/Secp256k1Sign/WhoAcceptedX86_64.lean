import ImportedProofs.Secp256k1Sign.WhoBadPairX86_64
import ImportedProofs.Secp256k1Sign.WhoQuietX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Discv5.Copy.X86_64

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}
variable {g f : Grants}


structure IdentityAccess (g : Grants) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (v : Cpu) : Prop where
  localIP : canonical (target l s.rip .copyLocal) = true
  remoteIP : canonical (target l s.rip .copyRemote) = true
  deriveIP : canonical (target l s.rip .derive) = true
  grant : Entry g (invokeSite l .copyLocal v)
  further : ∀ x xs, FirstID g l s i j v x xs → Entry g (invokeSite l .copyRemote x)

structure Accepted (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (v : Cpu) : Prop where
  key : publicKey (ephemeral i) = some pt
  active : Active s i j v
  pos : v.rip = s.rip + 110
  valid : i.layout.Valid i.send
  wait : waiting i = some j
  inputs : Ready i j pt (byteView v.mem)
  used : Consumed i (byteView v.mem)
  queue : PacketEncode.SameBytes i.mem (byteView v.mem) i.layout.actions
  saved : RecordBuild.X86_64.Saved s v
  clear : PushClear s i
  actions : ∀ p, i.layout.actions.Contains p → ∀ b < 8, p ≠ s.regs.rsp - 64 + BitVec.ofNat 64 b

theorem Accepted.start (h : Accepted l s i j pt v) (a : IdentityAccess g l s i j v) :
    IdentityStart g l s i j pt v :=
  ⟨h.active,h.pos,h.valid,h.wait,h.inputs,h.used,h.clear,a.localIP,a.remoteIP,a.deriveIP,
    a.grant,a.further⟩

theorem Checked.accept {q a auth sha d owner env tick ts ds tr}
    (h : Checked q a auth l s i j sha d owner env tick t x y ts ds tr)
    (o : AnswerEntry q a auth l s i j sha d owner)
    (access : SavedAccess s i a auth) (ok : publicKey (ephemeral i) = some pt) :
    Accepted l s i j pt (testedKey l y) := by
  obtain ⟨test,active,selected⟩ := h.sampled.2.2.2
  have ready := (selected.2.1 pt ok).2
  have ip : (testedKey l y).rip = s.rip + 110 := by rw [testedKey,test,ok];rfl
  exact ⟨ok,active,ip,h.start.valid,o.wait,ready,selected.1,h.actions,h.saved o access,
    h.start.clear,fun p seen => (o.access _ _ h.arrived).2.push p (.inr seen)⟩

end Discv5.OnWhoareyou.X86_64
