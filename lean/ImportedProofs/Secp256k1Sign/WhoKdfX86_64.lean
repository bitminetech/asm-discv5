import ImportedProofs.Secp256k1Sign.WhoKdfFrameX86_64
import ImportedProofs.Secp256k1Sign.WhoQuietX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Discv5.Copy.X86_64 (Observation Grants)
open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.X86_64 (Completed)
open Crypto.HMACSHA256.X86_64 (savedBase)

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}
variable {g f : Grants}


open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.DeriveKeys.X86_64 (InstructionObservation)

variable {layout : DeriveKeys.X86_64.LinkLayout} {scope peer : BorrowScope}
  {auth other : Authority} {ev : List InstructionObservation}

def derivedState (l : LinkLayout) (v : Cpu) := execute (block l (.test .derived)) v


structure AfterDerive (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33) (u : Cpu) : Prop where
  key : publicKey (ephemeral i) = some pt
  wait : waiting i = some j
  kept : Intact s i u
  active : Active s i j u
  pc : u.rip = s.rip + if (DeriveKeys.reference (derivation i j)).isSome then 189 else 593
  used : Consumed i (byteView u.mem)
  result : Derived i j (byteView u.mem) (u.regs.get .rax)
  data : SignData i j pt (byteView u.mem)

structure KdfAccess (layout : DeriveKeys.X86_64.LinkLayout) (scope : BorrowScope)
    (auth : Authority) (i : Input) (u : Cpu) : Prop where
  entry : DeriveKeys.X86_64.Wrapper layout u auth
  borrow : ScopedAuthority scope auth
  stack : Within (DeriveKeys.X86_64.stack u) i.layout.stack

theorem AtDerive.advance {z : Cpu}
    (h : AtDerive g l s i j pt u x y xs ys)
    (access : KdfAccess layout scope auth i (invokeSite l .derive y))
    (exit : canonical (s.rip + 593) = true)
    (run : Derive.Returned layout scope auth i j (invokeSite l .derive y) z ev) :
    AfterDerive s i j pt (derivedState l z) := by
  have call := h.copies.derive
  have w := h.accepted.wait
  obtain ⟨active,_,used,res,data⟩ := call.leave h.copies.bytes run.result h.kept.valid access.stack
  have kept := h.kept.derive call w run.result access.stack
  obtain ⟨ip,live,regs,mem,_⟩ := Derive.branch run l s.rip call.back exit
  unfold derivedState
  refine ⟨h.accepted.key,w,⟨kept.valid,kept.free,kept.actions,?_,?_⟩,⟨?_,live,?_,?_,?_,?_⟩,ip,?_,?_,?_⟩
  · rw [mem]; exact kept.queue
  · intro b hb
    rw [mem]; exact kept.saved b hb
  · rw [regs]; exact active.stack
  · rw [regs]; exact active.slot
  · rw [regs]; exact active.state
  · rw [regs]; exact active.challenge
  · rw [regs]; exact active.work
  · rw [mem]; exact used
  · rw [mem,regs]; exact res
  · rw [mem]; exact data

theorem AtDerive.pair {X Y : Cpu}
    (h : AtDerive g l s i j pt u x y xs ys) (h' : AtDerive f l t k j qt v X Y xs ys)
    (left : KdfAccess layout scope auth i (invokeSite l .derive y))
    (right : KdfAccess layout peer other k (invokeSite l .derive Y))
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : HandshakePublic i k)
    (exit : canonical (s.rip + 593) = true) :
    ∃ ev z w, Derive.Returned layout scope auth i j (invokeSite l .derive y) z ev ∧
      Derive.Returned layout peer other k j (invokeSite l .derive Y) w ev ∧
      AfterDerive s i j pt (derivedState l z) ∧ AfterDerive t k j qt (derivedState l w) ∧
      ev.length ≤ DeriveKeys.X86_64.limit := by
  have a := h.copies
  have b := h'.copies
  obtain ⟨ev,z,w,one,two,bound⟩ := Derive.pair left.entry right.entry left.borrow right.borrow
    (a.derive.args a.bytes) (b.derive.args b.bytes) (a.derive.together b.derive pc sp)
    pub h.accepted.wait (by rw [h.accepted.key];rfl)
  exact ⟨ev,z,w,one,two,h.advance left exit one,h'.advance right (pc ▸ exit) two,bound⟩

end Discv5.OnWhoareyou.X86_64
