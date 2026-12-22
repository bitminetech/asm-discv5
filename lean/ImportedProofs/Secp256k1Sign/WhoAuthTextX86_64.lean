import ImportedProofs.Secp256k1Sign.WhoKdfTextX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


open Discv5.SendMessage (Within offset_within)

def AuthStates.visits (w : AuthStates) (l : LinkLayout) (t : Cpu) :=
  callVisits l .sign t ++ [(.test .signed,w.out)]

theorem AuthPath.loaded {H w} (a : AuthPath l H s i idx pt keys t w)
    (h : TextLoans W l s i) (text : Retains W s t)
    (protectedBytes : ∀ q, W q → textByte s q ∨ H.caller q) :
    Loaded W s (w.visits l t) ∧ Retains W s (signedState l w.out) := by
  obtain ⟨stage,entered⟩ := (plain_sign l).loaded a.site.ip a.before.active.stack a.before.active.live h text
  obtain ⟨_,_,_,eq,grant,_,_,post⟩ := a.call
  rw [eq] at grant post
  have valid := a.before.kept.valid
  have room := valid.room
  have area : Within (signatureArea i) i.layout.scratch :=
    offset_within (off := 1296) (n := 64) valid.scratch.1 (by omega) (by decide)
  have output : IDSign.X86_64.output (invokeSite l .sign t) = signatureArea i := by
    rw [IDSign.X86_64.output,a.site.call.args.output]
    rfl
  have done : Retains W s w.out := by
    apply entered.next
    intro q hit
    have free := h.separate q hit
    apply post.frame q
    · rcases protectedBytes q hit with ⟨b,hb,rfl⟩ | outer
      · exact grant.1.text b hb
      · exact grant.2 q outer
    · exact fun stack => free.stack (grant.1.stack.2 _ stack)
    · rw [output]
      exact fun sign => free.held (.inr (area.2 _ sign))
  exact ⟨stage.append (Loaded.single (b := .test .signed) (post.pc.trans a.site.call.back) done),
    done.via (Sign.branch a.site.call.args post l s.rip a.site.call.back grant.1.exit).2.2.2.2.1⟩

end Discv5.OnWhoareyou.X86_64
