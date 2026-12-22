import ImportedProofs.Secp256k1Sign.WhoMessageSameARM64

import ImportedProofs.Secp256k1Sign.WhoSealedARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.RequestMessage.ARM64 (Entry completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : State} {i : Input} {j : Nat} {l : LinkLayout}


open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (read8_of_cell)

attribute [local irreducible] invokeSite

open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {k : Input} {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {x y : State} {tr : List RequestMessage.ARM64.Access}

structure MessageStart (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (u : State) : Prop where
  ready : AtMessage s i j pt keys sig u
  input : i.Valid
  pending : waiting i = some j
  first : Within ⟨(stack (invokeSite l .message u)).base,(stack (invokeSite l .message u)).size⟩ i.layout.stack
  second : Within ⟨(nested (invokeSite l .message u)).base,(nested (invokeSite l .message u)).size⟩ i.layout.stack
  entry : Entry (invokeSite l .message u)

structure AfterMessage (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (u x : State)
    (tr : List RequestMessage.ARM64.Access) : Prop where
  run : completed (invokeSite l .message u) x tr
  kept : Intact s i x
  active : Sending s i j x
  pc : x.pc = s.pc + 432
  data : ForMessage i pt keys sig (invokeSite l .message u).mem
  msg : Plaintext i j x.mem
  frame : Changes (held i) (invokeSite l .message u).mem x.mem (messageWrites i)

theorem MessageStart.prepare (a : MessageStart l s i j pt keys sig u) :
    MessageCall l s i j (invokeSite l .message u) ∧ MessageArgs i j (invokeSite l .message u) ∧
    ForMessage i pt keys sig (invokeSite l .message u).mem :=
  a.ready.active.to_message a.ready.pc a.ready.data a.ready.kept.valid a.input a.pending l

theorem MessageStart.advance (a : MessageStart l s i j pt keys sig u)
    (run : completed (invokeSite l .message u) x tr) (msg : Plaintext i j x.mem) :
    AfterMessage l s i j pt keys sig u x tr := by
  obtain ⟨call,args,data⟩ := a.prepare
  have first := a.ready.kept.invoke (plain_message l) a.ready.pc
  obtain ⟨active,ip,frame⟩ := call.leave args first.valid a.first a.second a.entry run
  exact ⟨run,Intact.message call args first a.first a.second a.entry run,active,ip,data,msg,frame⟩

theorem MessageStart.pair (a : MessageStart l s i j pt keys sig u)
    (b : MessageStart l t k j qt keys' sig' v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : MessagePublic i k j) :
    ∃ x y tr, AfterMessage l s i j pt keys sig u x tr ∧ AfterMessage l t k j qt keys' sig' v y tr ∧
      tr.length ≤ 6800 ∧ invokeEvents l .message u = invokeEvents l .message v := by
  obtain ⟨left,args,_⟩ := a.prepare
  obtain ⟨right,otherArgs,_⟩ := b.prepare
  have same := left.same right args otherArgs a.input b.input a.pending b.pending pc sp pub
  obtain ⟨x,y,tr,one,two,bound,msg,msg',_⟩ := message_pair args otherArgs a.input b.input
    a.pending b.pending a.entry b.entry same
  exact ⟨x,y,tr,a.advance one msg,b.advance two msg',bound,
    (plain_message l).events pc sp a.ready.pc b.ready.pc a.ready.active.stack b.ready.active.stack⟩

end Discv5.OnWhoareyou.ARM64
