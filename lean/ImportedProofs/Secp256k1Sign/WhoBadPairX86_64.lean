import ImportedProofs.Secp256k1Sign.WhoInvalidX86_64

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


open Discv5.IDVerify.X86_64.CallerABI (returnPC)

theorem AnswerEntry.invalid_pair
    (left : AnswerEntry q a auth l s i j sha d g) (right : AnswerEntry p b owner l u k j sha d f)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : ControlPublic i k)
    (bad : publicKey (ephemeral i) = none)
    (env : Environment a) (other : Environment b) (tick start : Nat)
    (access : SavedAccess s i a auth) (access' : SavedAccess u k b owner)
    (ret : canonical (returnPC s) = true) (ret' : canonical (returnPC u) = true) :
    ∃ t x y T X Y ts xs tr, Checked q a auth l s i j sha d g env tick t x y ts xs tr ∧
      Checked p b owner l u k j sha d f other start T X Y ts xs tr ∧
      Invalid l s i y ∧ Invalid l u k Y ∧ ts.length ≤ 4053 ∧ tr.length ≤ budget ∧
      badEvents l i s t x y = badEvents l k u T X Y := by
  obtain ⟨t,x,y,T,X,Y,ts,xs,tr,h,g',limit,bound,same,_⟩ := left.pair right pc sp pub env other tick start
  have bad' : publicKey (ephemeral k) = none := by
    have eq := pub.drawn j left.wait
    rw [bad] at eq
    cases r : publicKey (ephemeral k) with
    | none => rfl
    | some _ => rw [r] at eq; contradiction
  have one := h.invalid left access ret bad
  have two := g'.invalid right access' ret' bad'
  refine ⟨t,x,y,T,X,Y,ts,xs,tr,h,g',one,two,limit,bound,?_⟩
  rw [badEvents,badEvents,same,one.trace,two.trace,badExit,badExit,pc,sp]

end Discv5.OnWhoareyou.X86_64
