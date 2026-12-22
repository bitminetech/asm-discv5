import ImportedProofs.Secp256k1Sign.WhoKdfTextARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


open Discv5.SendMessage (Within offset_within)

def AuthStates.visits (w : AuthStates) (l : LinkLayout) (t : State) :=
  enter l .sign t ++ [(.test .signed,w.out)]

theorem AuthPath.loaded {H w} (a : AuthPath l H s i idx pt keys t w)
    (h : TextLoans W l s i) (text : Retains W s t)
    (protectedBytes : ∀ q, W q → textByte s q ∨ H.caller q) :
    Loaded W s (w.visits l t) ∧ Retains W s (signedState l w.out) := by
  obtain ⟨stage,entered⟩ := (plain_sign l).loaded a.site.ip text
  obtain ⟨_,_,_,_,grant,_,keep⟩ := a.call
  have valid := a.before.kept.valid
  have room := valid.room
  have area : Within (signatureArea i) i.layout.scratch :=
    offset_within (off := 1296) (n := 64) valid.scratch.1 (by omega) (by decide)
  have output : IDSign.ARM64.output (invokeSite l .sign t) = signatureArea i := by
    rw [IDSign.ARM64.output,a.site.call.args.output]
    rfl
  have done : Retains W s w.out := by
    apply entered.next
    intro q hit
    have free := h.separate q hit
    apply keep q
    · rcases protectedBytes q hit with ⟨b,hb,rfl⟩ | outer
      · exact grant.1.access.text b hb
      · exact grant.2 q outer
    rintro (stack|sign)
    · exact free.stack (grant.1.access.stack.2 _ stack)
    · rw [output] at sign
      exact free.held (.inr (area.2 _ sign))
  exact ⟨stage.append (Loaded.single (b := .test .signed) (a.returned.pc.trans a.site.call.back) done),
    done.setPC (Sign.branch a.site.call.args a.returned l s.pc a.site.call.back).2⟩

end Discv5.OnWhoareyou.ARM64
