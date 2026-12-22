import ImportedProofs.Secp256k1Sign.WhoMessageSameX86_64

import ImportedProofs.Secp256k1Sign.WhoSealedX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.RequestMessage.X86_64 (Entry completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : Cpu} {i : Input} {j : Nat} {l : LinkLayout}


open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.X86_64 (savedBase)
attribute [local irreducible] invokeSite

open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {k : Input} {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {x y : Cpu} {tr : List RequestMessage.X86_64.Access} {owner other : MsgFinish.X86_64.Authority}

structure MessageStart (owner : MsgFinish.X86_64.Authority) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (u : Cpu) : Prop where
  ready : AtMessage s i j pt keys sig u
  input : i.Valid
  pending : waiting i = some j
  ok : canonical (target l s.rip .message) = true
  clear : PushClear s i
  first : Within ⟨(stack (invokeSite l .message u)).base,(stack (invokeSite l .message u)).size⟩ i.layout.stack
  second : Within ⟨(nested (invokeSite l .message u)).base,(nested (invokeSite l .message u)).size⟩ i.layout.stack
  entry : Entry owner (invokeSite l .message u)

structure AfterMessage (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (u x : Cpu)
    (tr : List RequestMessage.X86_64.Access) : Prop where
  run : completed (invokeSite l .message u) x tr
  kept : Intact s i x
  active : Sending s i j x
  pc : x.rip = s.rip + 466
  data : ForMessage i pt keys sig (byteView (invokeSite l .message u).mem)
  msg : Plaintext i j (byteView x.mem)
  frame : Changes (held i) (byteView (invokeSite l .message u).mem) (byteView x.mem) (messageWrites i)

theorem MessageStart.prepare (a : MessageStart owner l s i j pt keys sig u) :
    MessageCall l s i j (invokeSite l .message u) ∧ MessageArgs i j (invokeSite l .message u) ∧
    ForMessage i pt keys sig (byteView (invokeSite l .message u).mem) :=
  a.ready.active.to_message a.ready.pc a.ready.data a.ready.kept.valid a.input a.pending a.ok a.clear

theorem MessageStart.advance (a : MessageStart owner l s i j pt keys sig u)
    (run : completed (invokeSite l .message u) x tr) (msg : Plaintext i j (byteView x.mem)) :
    AfterMessage l s i j pt keys sig u x tr := by
  obtain ⟨call,args,data⟩ := a.prepare
  have first := a.ready.kept.invoke (plain_message l) a.ready.pc a.ready.active.stack a.ready.active.live a.ok
  obtain ⟨active,ip,frame⟩ := call.leave args first.valid a.first a.second a.entry run
  exact ⟨run,Intact.message call args first a.first a.second a.entry run,active,ip,data,msg,frame⟩

theorem MessageStart.pair (a : MessageStart owner l s i j pt keys sig u)
    (b : MessageStart other l t k j qt keys' sig' v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : MessagePublic i k j) :
    ∃ x y tr, AfterMessage l s i j pt keys sig u x tr ∧ AfterMessage l t k j qt keys' sig' v y tr ∧
      tr.length ≤ 1750 ∧ invokeEvents l .message u = invokeEvents l .message v := by
  obtain ⟨left,args,_⟩ := a.prepare
  obtain ⟨right,otherArgs,_⟩ := b.prepare
  have same := left.same right args otherArgs a.input b.input a.pending b.pending pc sp pub
  obtain ⟨x,y,tr,one,two,bound,msg,msg',_⟩ := message_pair args otherArgs a.input b.input
    a.pending b.pending a.entry b.entry same
  exact ⟨x,y,tr,a.advance one msg,b.advance two msg',bound,
    (plain_message l).events pc sp a.ready.pc b.ready.pc a.ready.active.stack b.ready.active.stack
      a.ready.active.live b.ready.active.live⟩

end Discv5.OnWhoareyou.X86_64
