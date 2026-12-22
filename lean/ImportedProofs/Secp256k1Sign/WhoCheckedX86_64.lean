import ImportedProofs.Secp256k1Sign.WhoPointReturnX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read Event Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.SendMessage (Within)
open Discv5.Init.X86_64.KeyCall (Entry CallResources Return budget)

set_option maxHeartbeats 2900000
set_option maxRecDepth 39000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : Cpu} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha : Val} {d : UInt32} {g f auth owner : Authority} {a b : BorrowScope} {tr xs : List Event}


variable {p q : RequestFind.X86_64.Authority} {env : Environment a} {other : Environment b} {tick start : Nat}
variable {ts : List RequestFind.X86_64.Access}

structure AnswerEntry (q : RequestFind.X86_64.Authority) (a : BorrowScope) (auth : Authority) (l : LinkLayout)
    (s : Cpu) (i : Input) (j : Nat) (sha : Val) (d : UInt32) (g : Authority) : Prop where
  opening : Opening q l s i
  wait : waiting i = some j
  access : ∀ t ts, Arrived q l s i t ts →
    canonical (target l s.rip .drawKey) = true ∧
    KeyGrants a auth l s i j sha d g (drawEntry l (dispatch l i t))

structure Checked (q : RequestFind.X86_64.Authority) (a : BorrowScope) (auth : Authority) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (sha : Val) (d : UInt32) (g : Authority) (env : Environment a) (tick : Nat) (t x y : Cpu) (ts : List RequestFind.X86_64.Access)
    (xs tr : List Event) : Prop where
  arrived : Arrived q l s i t ts
  start : ScalarStart a auth l s i j sha d g (drawEntry l (dispatch l i t))
  sampled : Sampled a auth l s i j sha d g env tick (drawEntry l (dispatch l i t)) x y xs tr
  actions : PacketEncode.SameBytes i.mem (byteView (execute (block l (.test .key)) y).mem) i.layout.actions

def keyEvents (l : LinkLayout) (i : Input) (s t x y : Cpu) :=
  prefixEvents l i s t ++ invokeEvents l .drawKey (dispatch l i t) ++ pointEvents l x y

theorem Checked.same {T X Y : Cpu}
    (h : Checked q a auth l s i j sha d g env tick t x y ts xs tr)
    (h' : Checked p b owner l u k j sha d f other start T X Y ts xs tr)
    (left : AnswerEntry q a auth l s i j sha d g) (right : AnswerEntry p b owner l u k j sha d f)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : ControlPublic i k) :
    keyEvents l i s t x y = keyEvents l k u T X Y ∧
      (execute (block l (.test .key)) y).regs.get .rax = (execute (block l (.test .key)) Y).regs.get .rax := by
  have prefixEq := h.arrived.same h'.arrived left.opening right.opening pc sp pub.toSearchPublic
  have callEq := draw_same l h.arrived.gate h'.arrived.gate pub.toSearchPublic pc sp
  have pointEq := pointView.same (l := l) pc sp
  constructor
  · rw [keyEvents,keyEvents,prefixEq,callEq,h.start.events h.sampled,h'.start.events h'.sampled,pointEq]
  · exact (h.sampled.2.2.2.2.2.pair h'.sampled.2.2.2.2.2 pub left.wait).1

theorem AnswerEntry.pair
    (left : AnswerEntry q a auth l s i j sha d g) (right : AnswerEntry p b owner l u k j sha d f)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : ControlPublic i k)
    (env : Environment a) (other : Environment b) (tick start : Nat) :
    ∃ t x y T X Y ts xs tr, Checked q a auth l s i j sha d g env tick t x y ts xs tr ∧
      Checked p b owner l u k j sha d f other start T X Y ts xs tr ∧ ts.length ≤ 4053 ∧ tr.length ≤ budget ∧
      keyEvents l i s t x y = keyEvents l k u T X Y ∧ (execute (block l (.test .key)) y).regs.get .rax = (execute (block l (.test .key)) Y).regs.get .rax := by
  obtain ⟨t,T,ts,one,two,limit,_⟩ := left.opening.pair right.opening pc sp pub.toSearchPublic
  obtain ⟨read,first⟩ := left.access _ _ one
  obtain ⟨read',second⟩ := right.access _ _ two
  obtain ⟨x0,same⟩ := one.scalar left.opening left.wait rfl read first
  obtain ⟨x1,same'⟩ := two.scalar right.opening right.wait rfl read' second
  obtain ⟨x,y,X,Y,xs,tr,path,e,bound⟩ := x0.pair x1 pc sp pub env other tick start
  have h : Checked q a auth l s i j sha d g env tick t x y ts xs tr :=
    ⟨one,x0,path,same.trans (x0.actions path (fun q hit => first.push q (.inr hit)) first.queue)⟩
  have h' : Checked p b owner l u k j sha d f other start T X Y ts xs tr :=
    ⟨two,x1,e,same'.trans (x1.actions e (fun q hit => second.push q (.inr hit)) second.queue)⟩
  exact ⟨t,x,y,T,X,Y,ts,xs,tr,h,h',limit,bound,h.same h' left right pc sp pub⟩

end Discv5.OnWhoareyou.X86_64
