import ImportedProofs.Secp256k1Sign.WhoAuthPairARM64
import ImportedProofs.Secp256k1Sign.WhoStoredARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SendMessage (Within offset_within)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
  {x y : State} {xs : List Observation}
attribute [local irreducible] IDSign.reference DeriveKeys.reference publicKey ephemeral invokeSite

theorem PointCopy.same (a : PointCopy l s i j u) (b : PointCopy l t k j v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k) : PublicEq u v := by
  have dst : (outgoingPoint i).base = (outgoingPoint k).base :=
    congrArg (· + 1360) pub.context
  have src : (pointArea i).base = (pointArea k).base :=
    congrArg (· + 13128) pub.context
  exact ⟨by rw [a.pc,b.pc,pc],by rw [a.dst,b.dst,dst],by rw [a.src,b.src,src],
    by rw [a.len,b.len],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩

theorem Intact.point (h : Intact s i u) (site : PointCopy l s i j u)
    (entry : Entry u) (run : Completed u v xs) : Intact s i v := by
  have room := h.valid.room
  have dst : Within (outgoingPoint i) i.layout.scratch :=
    offset_within (off := 1360) (n := 33) h.valid.scratch.1 (by omega) (by decide)
  have moved := (site.leave entry run).2.2
  have queue := Copied.actions (dst := outgoingPoint i) (m := u.mem) (n := v.mem)
    moved h.valid dst (fun _ _ _ _ eq => eq)
  refine ⟨h.valid,h.free,h.queue.trans queue,?_⟩
  intro b hb
  apply Eq.trans _ (h.saved b hb)
  apply (_root_.ARM64.discv5_copy.equal.memorySafety u v xs entry run).2.1
  rintro ⟨n,hn,eq⟩
  rw [site.len] at hn
  rw [site.dst] at eq
  apply h.free b hb
  rw [eq]
  exact .inr (dst.2 _ (caller_region_contains_offset _ dst.1 n hn))

structure OfferStart (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (u : State) : Prop where
  signed : AfterSign s i j pt keys u
  success : IDSign.reference (signing i pt) = .ok sig
  input : i.Valid
  entry : Entry (invokeSite l .copyPoint u)

structure AtPut (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (u v : State) (xs : List Observation) : Prop where
  start : OfferStart l s i j pt keys sig u
  run : Completed (invokeSite l .copyPoint u) v xs
  next : HeaderActive s i j v
  pc : v.pc = s.pc + 244
  call : InstallEntry l s i j (invokeSite l .install v)
  offer : Offer i j pt keys sig (invokeSite l .install v).mem
  kept : Intact s i (invokeSite l .install v)

theorem OfferStart.ip (h : OfferStart l s i j pt keys sig u) :
    u.pc = s.pc + 224 := by rw [h.signed.pc,h.success];rfl

theorem OfferStart.call (h : OfferStart l s i j pt keys sig u) :
    PointCopy l s i j (invokeSite l .copyPoint u) :=
  (h.signed.active.copy_point h.ip l).1

theorem OfferStart.advance (h : OfferStart l s i j pt keys sig u)
    (run : Completed (invokeSite l .copyPoint u) v xs) : AtPut l s i j pt keys sig u v xs := by
  have a := h.signed
  obtain ⟨next,pc,_⟩ := h.call.leave h.entry run
  obtain ⟨call,offer⟩ := PointCopy.offer a.kept.valid h.input a.wait a.active h.ip
    (a.cert sig h.success) h.entry run
  have kept := a.kept.invoke (plain_copy_point l) h.ip
  have moved := kept.point h.call h.entry run
  exact ⟨h,run,next,pc,call,offer,moved.invoke (plain_install l) pc⟩

theorem OfferStart.pair (a : OfferStart l s i j pt keys sig u)
    (b : OfferStart l t k j qt keys' sig' v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k) :
    ∃ x y xs, AtPut l s i j pt keys sig u x xs ∧ AtPut l t k j qt keys' sig' v y xs ∧
      xs.length ≤ 169 ∧ invokeEvents l .copyPoint u = invokeEvents l .copyPoint v ∧
      invokeEvents l .install x = invokeEvents l .install y := by
  obtain ⟨x,y,xs,left,right,_,_,bound⟩ := copy_pair a.entry b.entry (a.call.same b.call pc sp pub)
  rw [a.call.len] at bound
  have first := a.advance left
  have second := b.advance right
  exact ⟨x,y,xs,first,second,bound,
    (plain_copy_point l).events pc sp a.ip b.ip a.signed.active.stack b.signed.active.stack,
    (plain_install l).events pc sp first.pc second.pc first.next.stack second.next.stack⟩

end Discv5.OnWhoareyou.ARM64
