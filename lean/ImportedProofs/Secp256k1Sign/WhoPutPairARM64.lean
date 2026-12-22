import ImportedProofs.Secp256k1Sign.WhoPutKeepARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open SendMessage (Within)
open SessionPut.ExpectedARM64 (EntryPolicy Completed)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2900000
set_option maxRecDepth 42000


variable {s t u v x y : State} {i k : Input} {j : Nat} {l : LinkLayout}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {tr : List SessionPut.ARM64.Access}


structure PutStart (l : LinkLayout)
    (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (u : State) : Prop where
  call : InstallEntry l s i j u
  kept : Intact s i u
  offer : Offer i j pt keys sig u.mem
  first : Within (⟨u.sp - 96,96⟩ : Region) i.layout.stack
  second : Within (⟨u.sp - 96 - 96,96⟩ : Region) i.layout.stack
  entry : EntryPolicy (target l s.pc .install) (s.pc + 276) u

structure AfterPut (s : State) (i : Input) (j : Nat) (keys : SessionKeys) (u v : State) : Prop where
  active : HeaderActive s i j v
  pc : v.pc = s.pc + 276
  selected : v.readReg64 .x0 = (chosenSlot i).base
  stored : Stored i keys u.mem v.mem
  kept : Intact s i v

theorem PutStart.leave (a : PutStart l s i j pt keys sig u) (run : Completed (target l s.pc .install) (s.pc + 276) u v tr) :
    AfterPut s i j keys u v := by
  obtain ⟨next,ip,result,stored⟩ :=
    a.call.stored a.kept.valid a.offer a.first a.second a.entry run
  exact ⟨next,ip,result,stored,a.kept.put a.call a.offer a.first a.second a.entry run⟩

theorem PutStart.pair (a : PutStart l s i j pt keys sig u)
    (b : PutStart l t k j qt keys' sig' v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : CachePublic i k) :
    ∃ x y tr, Completed (target l s.pc .install) (s.pc + 276) u x tr ∧
      Completed (target l t.pc .install) (t.pc + 276) v y tr ∧
      AfterPut s i j keys u x ∧ AfterPut t k j keys' v y ∧ tr.length ≤ 123269 := by
  have other := b.entry
  rw [← pc] at other
  have back := a.call.back.trans ((congrArg (· + 276) pc).trans b.call.back.symm)
  obtain ⟨x,y,tr,one,two,bound⟩ := put_pair a.entry other a.call.args b.call.args
    a.offer.session b.offer.session (by rw [a.call.pc,b.call.pc,pc])
    (by rw [a.call.stack,b.call.stack,sp]) back pub
  rw [pc] at two
  exact ⟨x,y,tr,one,two,a.leave one,b.leave two,bound⟩

end Discv5.OnWhoareyou.ARM64
