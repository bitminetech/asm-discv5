import ImportedProofs.Secp256k1Sign.WhoPutKeepX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open SendMessage (Within)
open SessionPut.ExpectedX86_64 (EntryPolicy Completed privateStack outputSlot)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2800000
set_option maxRecDepth 43000


variable {s t u v x y : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {tr : List SessionPut.X86_64.Access}
    {p q : SessionFind.X86_64.Authority} {g f g₂ f₂ : Copy.X86_64.Grants}

structure PutStart (p : SessionFind.X86_64.Authority) (g f : Copy.X86_64.Grants) (l : LinkLayout)
    (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (u : Cpu) : Prop where
  call : InstallEntry l s i j u
  kept : Intact s i u
  offer : Offer i j pt keys sig (byteView u.mem)
  sub : Within ⟨(privateStack u).base,(privateStack u).size⟩ i.layout.stack
  entry : EntryPolicy p g f (s.rip + 282) u

structure AfterPut (s : Cpu) (i : Input) (j : Nat) (keys : SessionKeys) (u v : Cpu) : Prop where
  active : HeaderActive s i j v
  pc : v.rip = s.rip + 282
  selected : v.regs.rax = (chosenSlot i).base
  stored : Stored i keys (byteView u.mem) (byteView v.mem)
  kept : Intact s i v

theorem PutStart.leave (a : PutStart p g f l s i j pt keys sig u) (run : Completed (s.rip + 282) u v tr) :
    AfterPut s i j keys u v := by
  obtain ⟨next,ip,result,stored⟩ :=
    a.call.stored a.kept.valid a.offer a.sub a.entry run
  exact ⟨next,ip,result,stored,a.kept.put a.call a.offer a.sub a.entry run⟩

theorem PutStart.pair (a : PutStart p g f l s i j pt keys sig u)
    (b : PutStart q g₂ f₂ l t k j qt keys' sig' v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : CachePublic i k) :
    ∃ x y tr, Completed (s.rip + 282) u x tr ∧
      Completed (t.rip + 282) v y tr ∧
      AfterPut s i j keys u x ∧ AfterPut t k j keys' v y ∧ tr.length ≤ 157585 := by
  have other := b.entry
  rw [← pc] at other
  have back := a.call.back.trans ((congrArg (· + 282) pc).trans b.call.back.symm)
  obtain ⟨x,y,tr,one,two,bound⟩ := put_pair a.entry other a.call.args b.call.args
    a.offer.session b.offer.session (by rw [a.call.pc,b.call.pc,pc])
    (by rw [a.call.stack,b.call.stack,sp]) back pub
  rw [pc] at two
  exact ⟨x,y,tr,one,two,a.leave one,b.leave two,bound⟩

end Discv5.OnWhoareyou.X86_64
