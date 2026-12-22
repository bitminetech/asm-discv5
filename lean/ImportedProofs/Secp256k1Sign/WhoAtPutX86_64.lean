import ImportedProofs.Secp256k1Sign.WhoAuthPairX86_64
import ImportedProofs.Secp256k1Sign.WhoStoredX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SendMessage (Within offset_within)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (savedBase)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
  {x y : Cpu} {xs : List Observation} {g f : Grants}
attribute [local irreducible] IDSign.reference DeriveKeys.reference publicKey ephemeral invokeSite

theorem PointCopy.same (a : PointCopy l s i j u) (b : PointCopy l t k j v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) : PublicEq u v := by
  have dst : (outgoingPoint i).base = (outgoingPoint k).base :=
    congrArg (· + 1360) pub.context
  have src : (pointArea i).base = (pointArea k).base :=
    congrArg (· + 13128) pub.context
  exact ⟨by rw [a.pc,b.pc,pc],by rw [a.dst,b.dst,dst],by rw [a.src,b.src,src],
    by rw [a.len,b.len],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩

theorem Intact.point (h : Intact s i u) (site : PointCopy l s i j u)
    (entry : Entry g u) (run : Completed u v xs) : Intact s i v := by
  have room := h.valid.room
  have dst : Within (outgoingPoint i) i.layout.scratch :=
    offset_within (off := 1360) (n := 33) h.valid.scratch.1 (by omega) (by decide)
  have moved := (site.leave entry run).2.2
  have queue := Copied.actions (dst := outgoingPoint i) (m := (byteView u.mem)) (n := (byteView v.mem))
    moved h.valid dst (fun _ _ _ _ eq => eq)
  refine ⟨h.valid,h.free,h.actions,h.queue.trans queue,?_⟩
  intro b hb
  apply Eq.trans _ (h.saved b hb)
  apply moved.frame
  intro n hn eq
  change savedBase s + BitVec.ofNat 64 b = (outgoingPoint i).base + BitVec.ofNat 64 n at eq
  apply h.free b hb
  rw [eq]
  exact .inr (dst.2 _ (caller_region_contains_offset _ dst.1 n hn))

structure OfferStart (g : Grants) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (u : Cpu) : Prop where
  signed : AfterSign s i j pt keys u
  success : IDSign.reference (signing i pt) = .ok sig
  input : i.Valid
  point : canonical (target l s.rip .copyPoint) = true
  put : canonical (target l s.rip .install) = true
  clear : PushClear s i
  entry : Entry g (invokeSite l .copyPoint u)

structure AtPut (g : Grants) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (u v : Cpu) (xs : List Observation) : Prop where
  start : OfferStart g l s i j pt keys sig u
  run : Completed (invokeSite l .copyPoint u) v xs
  next : HeaderActive s i j v
  pc : v.rip = s.rip + 256
  call : InstallEntry l s i j (invokeSite l .install v)
  offer : Offer i j pt keys sig (byteView (invokeSite l .install v).mem)
  kept : Intact s i (invokeSite l .install v)

theorem OfferStart.ip (h : OfferStart g l s i j pt keys sig u) :
    u.rip = s.rip + 231 := by rw [h.signed.pc,h.success];rfl

theorem OfferStart.call (h : OfferStart g l s i j pt keys sig u) :
    PointCopy l s i j (invokeSite l .copyPoint u) :=
  (h.signed.active.copy_point h.ip h.point h.clear).1

theorem OfferStart.advance (h : OfferStart g l s i j pt keys sig u)
    (run : Completed (invokeSite l .copyPoint u) v xs) : AtPut g l s i j pt keys sig u v xs := by
  have a := h.signed
  obtain ⟨next,pc,_⟩ := h.call.leave h.entry run
  obtain ⟨call,offer⟩ := PointCopy.offer a.kept.valid h.input a.wait a.active h.ip
    (a.cert sig h.success) h.point h.put h.clear h.entry run
  have kept := a.kept.invoke (plain_copy_point l) h.ip a.active.stack a.active.live h.point
  have moved := kept.point h.call h.entry run
  exact ⟨h,run,next,pc,call,offer,moved.invoke (plain_install l) pc next.stack next.live h.put⟩

theorem OfferStart.pair (a : OfferStart g l s i j pt keys sig u)
    (b : OfferStart f l t k j qt keys' sig' v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) :
    ∃ x y xs, AtPut g l s i j pt keys sig u x xs ∧ AtPut f l t k j qt keys' sig' v y xs ∧
      xs.length = 37 ∧ invokeEvents l .copyPoint u = invokeEvents l .copyPoint v ∧
      invokeEvents l .install x = invokeEvents l .install y := by
  obtain ⟨x,y,xs,left,right,_,_,bound⟩ := copy_pair a.entry b.entry (a.call.same b.call pc sp pub)
  rw [a.call.len] at bound
  have first := a.advance left
  have second := b.advance right
  exact ⟨x,y,xs,first,second,bound,
    (plain_copy_point l).events pc sp a.ip b.ip a.signed.active.stack b.signed.active.stack a.signed.active.live b.signed.active.live,
    (plain_install l).events pc sp first.pc second.pc first.next.stack second.next.stack first.next.live second.next.live⟩

end Discv5.OnWhoareyou.X86_64
